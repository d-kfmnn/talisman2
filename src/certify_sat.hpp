/*------------------------------------------------------------------------*/
/*! \file certify_sat.hpp
    \brief Isolated, one-shot SAT/LRAT certification of a single already-
    accepted LPAC GUESS axiom -- Phase B, sub-phase B1.

    This is deliberately unreachable from the exploratory guess-proving path
    (prove.cpp's prove_guess_SAT and friends). It exists only to take a
    GUESS axiom that TalisMan's own search has already accepted and produce
    an independent LRAT refutation for it, decoupled entirely from whichever
    prime(s)/factor(s) exploration happened to use. See the "Phase B" plan
    for the full design rationale (amulet2/src/sat.cpp's file-write-then-
    reread trick for stable LRAT clause ids, ported here verbatim).

    The PB block ("this exact integer sum never equals zero") is a small,
    from-scratch bit-serial adder encoder, not a call into pblib: pblib's
    PB2CNF normalizes GEQ into LEQ, folds negative weights into a bound
    offset, and drops literals whose weight exceeds the bound as unit
    clauses, all before AdderEncoding ever runs -- exactly reproducing that
    pipeline in Lean (Phase B2) would be a large, brittle undertaking for no
    benefit here. Since correctness only needs *some* sound encoding that a
    Lean mirror can match, this file does its own sign-folding (negative
    weight -> positive weight on the negated literal, folded into a bias)
    and its own fixed-shape ripple-carry adder over arbitrary-precision
    (mpz_class) weights -- which also removes pblib's int64_t ceiling on
    coefficient magnitude entirely, so every GUESS axiom is certifiable
    regardless of size, not just ones under a fixed bound.

  Part of TalisMan
  Copyright(C) 2025 TalisMan-Developers
*/
/*------------------------------------------------------------------------*/
#ifndef TALISMAN_SRC_CERTIFY_SAT_H_
#define TALISMAN_SRC_CERTIFY_SAT_H_
/*------------------------------------------------------------------------*/
#include <cstdint>
#include <cstdio>
#include <optional>
#include <string>
#include <unordered_map>
#include <vector>

#include "gate.hpp"
#include "polynomial.hpp"
#include "subcircuit.hpp"
/*------------------------------------------------------------------------*/

namespace talisman {

/**
    Consumer of a CNF clause stream. Mirrors amulet2/src/substitution.h's
    CnfSink: one encoding function drives either sink, so the exact clauses
    that get LRAT-traced are provably the same ones a caller can dump for
    independent, external cross-checking.
*/
class CnfSink {
  public:
  virtual ~CnfSink() {}
  virtual void header(int vars, int clauses) = 0;
  virtual void clause(const int* lits, int n) = 0;
};

/// CnfSink that writes the encoding as DIMACS to a file.
class FileCnfSink : public CnfSink {
  public:
  explicit FileCnfSink(FILE* f)
    : file(f) {}

  void header(int vars, int clauses) override;
  void clause(const int* lits, int n) override;

  private:
  FILE* file;
};

/**
    A fresh, local, dense variable numbering for one subcircuit, built
    purely for one certifying re-solve -- independent of the gates' global
    AIG variable ids. sc.inputs get local vars 1..ninputs (existing order);
    sc.nodes get local vars ninputs+1..M-1, ordered so every gate's children
    get a smaller local var than the gate itself (required both for a
    well-formed direct encoding and, in Phase B2, to reuse AMulet2's Aig.lean
    as-is: its positionally-dense Aig type assumes exactly this shape).
*/
struct SubcircuitNumbering {
  std::unordered_map<Gate*, int> local_of;
  std::vector<Gate*> global_of;// index 0 unused; local var i -> global_of[i]
  int ninputs = 0;
};

SubcircuitNumbering
number_subcircuit(Subcircuit& sc);

/**
    Emits sc's Tseitin clauses through `sink`, using `num`'s local numbering
    instead of each gate's own global AIG variable id. Mirrors
    Gate::get_cnf_encoding()'s clause shapes exactly (gate.cpp:156-196).
*/
void
encode_subcircuit_local(Subcircuit& sc,
                        const SubcircuitNumbering& num,
                        CnfSink& sink);

struct CertifiedGuessProof {
  std::string cnf_dimacs;// the exact DIMACS text the LRAT proof refers to
  std::string lrat_proof;// textual LRAT from CaDiCaL's tracer, trimmed: no
                         // deletions, only clauses the refutation uses
  int bit_width = 0;     // width B of the exact-arithmetic sum encoding used
  SubcircuitNumbering numbering;

  // Lean-consumable serializations of the two inputs the CNF above was
  // built from -- enough for a from-scratch Lean mirror of both
  // encode_subcircuit_local and certify_guess_axiom's adder construction to
  // independently reproduce the same clauses. Not needed by B1 itself
  // (only by B2's Lean-side validation and B3's certificate wiring).
  //
  // subcircuit_aig_data: "<ninputs> <nands> [<rhs0> <rhs1>]* 0", in
  // AMulet's own PacSat.Aig.parseAig format verbatim (local numbering,
  // AIGER-literal-encoded child references; a single-input/buffer gate's
  // absent second child is literal 1, AIGER's constant-true, matching
  // Aig.denote's own semantics with no special-casing needed).
  std::string subcircuit_aig_data;
  // axiom_data: "<n_terms> [<coeff> <k> <var_1>...<var_k>]*" -- Reflect
  // .lean's own Poly grammar verbatim (k=1 for a linear term citing one
  // local var, k=0 for the constant), so its existing parsePoly/Poly/
  // evalPoly are directly reusable rather than a new parser and a new
  // Lean-side polynomial representation. Coefficients are decimal strings,
  // arbitrary precision; local var ids match subcircuit_aig_data's numbering.
  std::string axiom_data;
};

/**
    Certifies that `axiom_poly` (as built for an LPAC GUESS axiom by
    lpac_axiom_for_guess) is identically zero for every Boolean assignment
    consistent with `sc`'s real gate semantics, via an isolated, one-shot
    SAT/LRAT refutation -- entirely decoupled from whatever exploratory
    search originally accepted the guess, and independent of how many
    primes (if any) contributed to `axiom_poly`'s coefficients.

    Returns std::nullopt (with a human-readable reason written to `*reason`
    when non-null) if `axiom_poly` and `sc` don't actually match up (a
    caller bug, not an expected outcome) or the bit-width the exact-integer
    encoding would need is absurdly large (a defensive sanity cap, not a
    real scope limit -- see certify_sat.cpp).

    A SAT result on the underlying re-solve (i.e. the axiom being checked
    turns out NOT to vanish identically) is treated as an internal error and
    aborts via die(): this function only ever runs on axioms TalisMan's own
    search has already accepted as correct, so a counterexample here means
    something upstream produced a false axiom, not that this one should
    quietly stay unverified. Concretely, this also is the only defense
    against a mis-derived `axiom_poly` (e.g. a partially-populated CoeffVec
    reconstructing the wrong integer, see the Phase B plan's B0 item 3): the
    SAT check independently re-verifies the exact polynomial `to_mpz()`
    handed it against the real subcircuit, from scratch, regardless of how
    that polynomial's coefficients were originally derived.
*/
std::optional<CertifiedGuessProof>
certify_guess_axiom(Subcircuit& sc,
                    const Polynomial& axiom_poly,
                    std::string* reason = nullptr);

// Same, with `num` already taken by number_subcircuit(sc) -- for a caller
// that certifies later than it chose the subcircuit (lpac.cpp defers
// certification to the end of the run). number_subcircuit orders by gate
// level, and levels are reassigned during the run (gate.cpp's FSA
// relevelling, reset_levels_to_orig), so the numbering has to be taken
// when the subcircuit is, not when it is certified.
std::optional<CertifiedGuessProof>
certify_guess_axiom(Subcircuit& sc,
                    SubcircuitNumbering num,
                    const Polynomial& axiom_poly,
                    std::string* reason = nullptr);

}// namespace talisman

#endif// TALISMAN_SRC_CERTIFY_SAT_H_
