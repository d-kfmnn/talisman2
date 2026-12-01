/*------------------------------------------------------------------------*/
/*! \file lpac.hpp
    \brief LPAC certificate emission (Phase A: nonlinear + linear-
    substitution derivation; Phase B: SAT-guess facts admitted as axioms
    each carrying its own independent LRAT certification, see
    certify_sat.hpp).

    Target format: PacSat/Reflect.lean's `checkCert`, unchanged --
    <axiom-block> <step-block> <target-poly>, where axioms and steps share
    one index space and a step's conclusion is `sum_k cofactor_k *
    env[premise_k]`.

    Steps build a running *accumulator* polynomial UP TO the target
    (spec_poly), not a chain of TalisMan's own successive `tmp` states --
    `checkCert` has no way to cite `tmp`'s starting value (spec_poly itself)
    as a premise, since nothing derives it. TalisMan's reduction computes
    `tmp_after = tmp_before - cofactor*reducer`; the certificate instead
    grows `accumulator_after = accumulator_before + cofactor*reducer`, which
    reaches spec_poly exactly when TalisMan's own tmp reaches zero. One step
    takes a block of consecutive reductions at once -- the previous step plus
    each block member's `cofactor*reducer` -- so the accumulator is stated
    once per block rather than once per reduction.

  Part of TalisMan
  Copyright(C) 2025 TalisMan-Developers
*/
/*------------------------------------------------------------------------*/
#ifndef TALISMAN_SRC_LPAC_H_
#define TALISMAN_SRC_LPAC_H_
/*------------------------------------------------------------------------*/
#include <cstdio>
#include <optional>
#include <string>
#include <utility>
#include <vector>

#include "gate.hpp"
#include "linpolynomial.hpp"
#include "polynomial.hpp"
#include "subcircuit.hpp"

namespace talisman {

// Set by --certify. When false, every function below is a no-op.
extern bool certify;

// Prepares axiom 1 (the modulus fact, 2^NN = 0) and resets all buffered
// state. Call once, after PRIMES/moduli and NN are set up, before any
// guess_and_prove work.
void lpac_init();

// Axiom 1's index (always 1) and content (the constant polynomial 2^NN),
// for building mod-rule cofactors at check_leading_coeff call sites.
int lpac_modulus_axiom_idx();
const Polynomial& lpac_modulus_axiom_content();

// Returns (creating on first use) the LPAC axiom index for gate g's
// definitional identity Polynomial::get_gate_poly(g) = g - c0*c1. Memoized
// per gate, so repeated citations (via try_reduce_by_stored_poly and the
// nonlinear path's has_gatepoly() reuse) all resolve to the same axiom.
int lpac_axiom_for_gate(Gate* g);

// Buffers a fresh GATE-type axiom for `content`, a multi-level substitution
// of gate identities decompose_all_gate_polynomials already built (gate.cpp)
// -- not re-derived step by step here, but still a purely definitional,
// deterministic consequence of the AIG's own AND-gate structure, so it is
// as sound as any single-level gate axiom, just wider in scope than the
// rest of Phase A's derivation. Always creates a new axiom (not memoized --
// the decomposition can revisit the same gate across rounds). Returns the
// new axiom's index; sets content's idx as a side effect. Only the fallback
// of lpac_step_for_decomposed; such an axiom cannot be checked in Lean.
int lpac_axiom_for_decomposed(Gate* g, Polynomial& content);

// Derives `content`, the polynomial of `parent` after its child `n` has been
// substituted by n's polynomial, as a step instead of an axiom: content =
// p - cof * q, where p and q are the current polynomials of parent and n --
// their gate axioms, or the steps of earlier decompositions -- and cof is
// the part of p that contains n, divided by n. Returns the step's index and
// sets content's idx, or returns -1 if content is not that polynomial.
int lpac_step_for_decomposed(Gate* parent, Gate* n, Polynomial& content);

// Counts a combined guess that combine_multimod_polies (guess_and_prove.cpp)
// dropped because its residues are not one small rational relation; the
// count is reported with the GUESS axioms.
void lpac_note_inconsistent_guess();

// Buffers a fresh axiom for a SAT-guess-derived linear fact `g`, established
// (by prove_guess_SAT, elsewhere, untraced) for gate `gate` -- never
// memoized, each guess is its own fact. `g` is CRT-merged across all
// configured primes by the time it reaches here, so no single prime/factor
// applies to the resulting axiom polynomial; certification (Phase B)
// re-derives it from scratch against a fresh, self-chosen modulus,
// independent of exploration's prime(s).
//
// `g` is monic, so its other coefficients can be fractions (1/2 for a
// (7,3) counter). The axiom is d * g for the lcm d of their denominators,
// whose coefficients are the integers of the guessed relation, and every
// lpac_accumulate citing it writes its cofactor divided by d.
//
// `sc` is the subcircuit `g` was established over -- must contain, closed
// under children, every gate `g` cites (certify_guess_axiom's precondition);
// this holds for any subcircuit that already justified `g`'s own
// exploratory SAT proof, since that proof would be unsound otherwise.
//
// Certification is deferred: this only allocates the index and records `sc`
// (with its local numbering, taken now). Most guesses are stored on their
// gate and many are never reduced by, so the first read of the buffered
// certificate (lpac_cert_string, lpac_flush, lpac_guess_records,
// lpac_all_axioms_lean_checkable) calls certify_guess_axiom only for the
// axioms some step cites, tagging the manifest `certified` (with the
// AIG/axiom/LRAT data as further manifest lines) or `unverified: <reason>`
// on the (expected-never, but handled) failure path, and drops every
// uncited one from the certificate. Returns the new axiom's index.
int lpac_axiom_for_guess(Gate* gate, const LinPolynomial& g, Subcircuit& sc);

// Grows the running accumulator by `cofactor * env[reducer_idx]` (cofactor
// == nullptr means cofactor 1). `reducer` must be the exact polynomial
// content already declared under `reducer_idx` (an axiom) -- needed to
// compute the accumulator's new value. The reduction becomes one summand of
// a step; a step covers a fixed number of consecutive reductions and
// concludes the accumulator after the last of them (lpac.cpp's
// kReductionsPerStep), and lpac_cert_string emits the final, partial one.
void lpac_accumulate(int reducer_idx,
                     const Polynomial& reducer,
                     const Polynomial* cofactor = nullptr);

// Convenience for a pure-scalar cofactor (LinPolynomial::reduce_by,
// try_eliminate_linear_output, try_reduce_by_stored_poly).
void lpac_accumulate_scalar(int reducer_idx,
                            const Polynomial& reducer,
                            const CoeffVec& scalar);

// Builds a one-term constant Polynomial (degree-0 monomial) from a scalar --
// a small helper for building cofactors at call sites.
Polynomial lpac_const_poly(const CoeffVec& scalar);
Polynomial lpac_const_poly(int32_t scalar);

// The numeric certificate line itself (axioms, then steps, then target),
// exactly what lpac_flush's last output line is -- but read-only, does not
// reset buffered state. Exposed so the whole-circuit Lean emitter (C6) can
// embed the same certificate as `def certTM : String := "..."` without
// racing lpac_flush's own reset; call before lpac_flush, not after.
std::string lpac_cert_string(const Polynomial& target);

// Writes the buffered certificate to `file` as `def cert : String := "..."`
// preceded by a GATE/GUESS manifest comment header, then resets all
// buffered state. Call exactly once, only after guess_and_prove() returns
// true; `target` is the specification polynomial the last accumulator step
// must match. A failed run must never call this -- no partial certificate.
void lpac_flush(FILE* file, const Polynomial& target);

// ---------------------------------------------------------------------
// Phase C: data for the whole-circuit Lean assembly (TalismanEncode.lean/
// TalismanAlign.lean's consumer, wired up in C6). All three accessors below
// read the same buffered state lpac_flush writes out and resets -- call
// them before lpac_flush, not after, for a given certificate run.
// ---------------------------------------------------------------------

// One certified GUESS axiom's data, straight from its CertifiedGuessProof
// (certify_sat.hpp) -- the typed structure the Lean emitter (C6) turns into
// a `GuessRecordTM` literal, sidestepping any re-parsing of the manifest's
// human-readable `# GUESS axiom ...` comment lines (which stay as Phase B's
// plain-text audit trail, unchanged).
struct LpacGuessRecord {
  int idx = 0;
  std::string aig;             // subcircuit_aig_data, unchanged
  std::string poly;             // axiom_data, unchanged
  std::string local_to_global; // "<n> [<var>]*", numbering.global_of[1..],
                               // one whole-circuit variable number per
                               // subcircuit-local variable -- the data
                               // TalismanAlign.lean's alignOkTM needs and
                               // B1/B2/B3 never had to serialize, since they
                               // stop at the subcircuit-local fact.
  std::string lrat;             // lrat_proof, unchanged
};

// Every GUESS axiom some step cites, certified, in creation order.
const std::vector<LpacGuessRecord>& lpac_guess_records();

// Every single-level GATE axiom emitted so far this run: (axiom idx, gate's
// own variable number, i.e. get_var() >> 1 -- write_poly's own convention).
// Built directly from the existing gate_axiom_idx memoization table, so
// TalismanEncode.lean's axiomsOkTM can look a gate axiom's AIG index up by
// array index instead of inspecting the axiom polynomial's own shape.
const std::vector<std::pair<int, int>>& lpac_gate_axiom_table();

// False (with a specific reason naming the offending axiom index) if any
// axiom emitted so far this run can't be classified into {modulus,
// single-level GATE, certified GUESS} -- a multi-level decomposition axiom
// (lpac_axiom_for_decomposed), or a cited GUESS axiom that failed its own
// certification. The whole-circuit Lean emitter (C6) must refuse to write a
// .lean file rather than silently omitting the unclassifiable axiom.
bool lpac_all_axioms_lean_checkable(std::string* reason);

}// namespace talisman

#endif// TALISMAN_SRC_LPAC_H_
