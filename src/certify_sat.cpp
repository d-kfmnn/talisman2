/*------------------------------------------------------------------------*/
/*! \file certify_sat.cpp
    \brief LRAT certification of a single GUESS axiom -- see certify_sat.hpp.

  Part of TalisMan
  Copyright(C) 2025 TalisMan-Developers
*/
/*------------------------------------------------------------------------*/
#include "certify_sat.hpp"

#include <algorithm>
#include <cadical.hpp>

#include "cadical_lock.hpp"
#include <cstdlib>
#include <cstring>
#include <memory>
#include <gmpxx.h>
#include <sstream>

#include "signal_statistics.hpp"

using namespace talisman;

namespace talisman {

namespace {

// ERROR CODES (this file's own block; the command-line codes are 100-108 in
// talisman.cpp, lean.cpp has 114 and 115, and the "no LPAC index" checks in
// polynomial.cpp and linpolynomial.cpp have 117):
constexpr int err_certify_tmpfile = 110;// couldn't open a temp file
constexpr int err_certify_dimacs = 111; // CaDiCaL rejected the reread cnf
constexpr int err_certify_unsound = 112;// re-solve found a counterexample
constexpr int err_certify_scope = 113;  // axiom/subcircuit mismatch (caller bug)
constexpr int err_certify_lrat = 116;   // CaDiCaL's LRAT text is not as expected

// Cuts CaDiCaL's textual LRAT down to what verifyCert needs: no deletion
// lines (verifyCert never relies on a clause having been deleted), and only
// the learned clauses the empty clause depends on through hints -- about
// half of them, and a third of the bytes are deletions. The kept clauses are
// renumbered consecutively after the CNF's own `num_clauses`, in their
// original order, so every hint still refers to an earlier clause. The
// result is checked by verifyCert exactly like the original would be;
// trimming only changes its size.
std::string
trim_lrat(const std::string& lrat, int64_t num_clauses) {
  struct Learned {
    std::vector<int64_t> lits;
    std::vector<int64_t> hints;
  };
  std::vector<Learned> learned;
  std::unordered_map<int64_t, size_t> pos;// learned clause id -> index
  size_t empty = SIZE_MAX;

  const char* p = lrat.c_str();
  const char* end = p + lrat.size();
  auto next_int = [&](const char*& q, const char* eol) {
    while(q < eol && *q == ' ')
      q++;
    char* after;
    long long v = strtoll(q, &after, 10);
    if(after == q || after > eol)
      die(err_certify_lrat, "certify_sat: malformed LRAT line");
    q = after;
    return static_cast<int64_t>(v);
  };

  while(p < end) {
    const char* eol = static_cast<const char*>(memchr(p, '\n', end - p));
    if(!eol)
      eol = end;
    const char* q = p;
    while(q < eol && *q == ' ')
      q++;
    if(q < eol) {
      int64_t id = next_int(q, eol);
      while(q < eol && *q == ' ')
        q++;
      if(q < eol && *q != 'd') {
        Learned c;
        for(int64_t l; (l = next_int(q, eol)) != 0;)
          c.lits.push_back(l);
        for(int64_t h; (h = next_int(q, eol)) != 0;)
          c.hints.push_back(h);
        if(id <= num_clauses || pos.contains(id))
          die(err_certify_lrat, "certify_sat: LRAT reuses clause id %lld",
              static_cast<long long>(id));
        pos[id] = learned.size();
        if(c.lits.empty() && empty == SIZE_MAX)
          empty = learned.size();
        learned.push_back(std::move(c));
      }
    }
    p = eol + 1;
  }
  if(empty == SIZE_MAX)
    die(err_certify_lrat, "certify_sat: LRAT proof derives no empty clause");

  std::vector<bool> needed(learned.size(), false);
  std::vector<size_t> stack{ empty };
  while(!stack.empty()) {
    size_t k = stack.back();
    stack.pop_back();
    if(needed[k])
      continue;
    needed[k] = true;
    for(int64_t h : learned[k].hints) {
      int64_t a = h < 0 ? -h : h;
      if(a <= num_clauses)
        continue;
      auto it = pos.find(a);
      if(it == pos.end())
        die(err_certify_lrat, "certify_sat: LRAT hint %lld is no clause",
            static_cast<long long>(h));
      stack.push_back(it->second);
    }
  }

  std::vector<int64_t> new_id(learned.size(), 0);
  int64_t next_id = num_clauses + 1;
  std::ostringstream out;
  for(size_t k = 0; k <= empty; k++) {
    if(!needed[k])
      continue;
    new_id[k] = next_id++;
    out << new_id[k];
    for(int64_t l : learned[k].lits)
      out << ' ' << l;
    out << " 0";
    for(int64_t h : learned[k].hints) {
      int64_t a = h < 0 ? -h : h;
      int64_t m = a <= num_clauses ? a : new_id[pos.at(a)];
      if(m == 0)
        die(err_certify_lrat, "certify_sat: LRAT hint %lld is no earlier "
            "clause", static_cast<long long>(h));
      out << ' ' << (h < 0 ? -m : m);
    }
    out << " 0\n";
  }
  return out.str();
}

// / Reads the whole of an open stream into a string, from its start.
// / Mirrors amulet2/src/sat.cpp's slurp() exactly.
std::string
slurp(FILE* file) {
  std::string res;
  char buf[1 << 16];
  size_t n;

  rewind(file);
  while((n = fread(buf, 1, sizeof buf, file)))
    res.append(buf, n);

  return res;
}

// / CnfSink that just buffers every clause in memory. Used to assemble the
// / subcircuit's Tseitin clauses before the adder network's aux-variable
// / high-water-mark is known, since DIMACS needs the true final var/clause
// / counts in its header before any clause line.
class CollectingCnfSink : public CnfSink {
  public:
  std::vector<std::vector<int>> clauses;

  void header(int, int) override {}// final counts are computed by the caller

  void clause(const int* lits, int n) override {
    clauses.emplace_back(lits, lits + n);
  }
};

int
to_local_literal(const SubcircuitNumbering& num, unsigned aiger_lit) {
  Gate* g = gate(static_cast<int>(aiger_lit));
  auto it = num.local_of.find(g);
  if(it == num.local_of.end())
    die(err_certify_scope,
        "certify_sat: subcircuit gate's child is outside the numbered "
        "subcircuit -- subcircuit is not closed under its own children");
  int local = it->second;
  return (aiger_lit & 1u) ? -local : local;
}

// Local var -> AIGER-style literal (2*var+phase), for the Lean Aig string
// -- distinct from to_local_literal's CNF-style signed-int literal.
unsigned
to_local_aiger_literal(const SubcircuitNumbering& num, unsigned aiger_lit) {
  Gate* g = gate(static_cast<int>(aiger_lit));
  auto it = num.local_of.find(g);
  if(it == num.local_of.end())
    die(err_certify_scope,
        "certify_sat: subcircuit gate's child is outside the numbered "
        "subcircuit -- subcircuit is not closed under its own children");
  return static_cast<unsigned>(it->second) * 2u + (aiger_lit & 1u);
}

// PacSat.Aig.parseAig's own format: "<ninputs> <nands> [<rhs0> <rhs1>]*
// <nouts> ..." -- nouts=0 here (outputs are unused; every gate's own
// literal is read directly via Aig.denote, not through the output array).
std::string
aig_string_for(Subcircuit& sc, const SubcircuitNumbering& num) {
  std::ostringstream out;
  out << num.ninputs << ' ' << sc.nodes.size();
  // num.global_of[ninputs+1 ..] holds sc.nodes in the exact topologically-
  // sorted order number_subcircuit assigned them local vars in.
  for(size_t local = static_cast<size_t>(num.ninputs) + 1;
      local < num.global_of.size();
      local++) {
    Gate* g = num.global_of[local];
    unsigned ch0 = g->get_ch0();
    unsigned ch1 = g->get_ch1();
    unsigned rhs0 = to_local_aiger_literal(num, ch0);
    unsigned rhs1 = (ch1 == 1) ? 1u : to_local_aiger_literal(num, ch1);
    out << ' ' << rhs0 << ' ' << rhs1;
  }
  out << " 0";
  return out.str();
}

// PacSat.Reflect's own Poly grammar verbatim: "<n_terms>
// [<coeff> <k> <var_1>...<var_k>]*" -- k=1 for a linear term (one local
// var), k=0 for the constant -- so Reflect.lean's existing, already-tested
// parsePoly/Poly/evalPoly can be reused directly for these coefficients
// instead of a new parser and a new Lean-side polynomial representation.
std::string
axiom_data_for(const std::vector<std::pair<int32_t, mpz_class>>& raw_terms,
              const mpz_class& raw_constant) {
  std::ostringstream out;
  size_t n_terms = raw_terms.size() + (raw_constant != 0 ? 1 : 0);
  out << n_terms;
  for(const auto& [local, coeff] : raw_terms)
    out << ' ' << coeff.get_str() << " 1 " << local;
  if(raw_constant != 0)
    out << ' ' << raw_constant.get_str() << " 0";
  return out.str();
}

}// namespace

void
FileCnfSink::header(int vars, int clauses) {
  fprintf(file, "p cnf %i %i\n", vars, clauses);
}

void
FileCnfSink::clause(const int* lits, int n) {
  for(int i = 0; i < n; i++)
    fprintf(file, "%d ", lits[i]);
  fputs("0\n", file);
}

SubcircuitNumbering
number_subcircuit(Subcircuit& sc) {
  SubcircuitNumbering num;
  num.global_of.push_back(nullptr);// local var 0 is unused (1-indexed)

  for(Gate* g : sc.inputs) {
    num.local_of[g] = static_cast<int>(num.global_of.size());
    num.global_of.push_back(g);
  }
  num.ninputs = static_cast<int>(sc.inputs.size());

  // sc.nodes, topologically sorted so every gate's children get a smaller
  // local var than the gate itself -- required both for encode_subcircuit_
  // local below and, in Phase B2, to reuse AMulet2's Aig.lean as-is.
  std::vector<Gate*> nodes_sorted = sc.nodes;
  std::sort(nodes_sorted.begin(), nodes_sorted.end(), [](Gate* a, Gate* b) {
    return a->get_level() < b->get_level();
  });

  for(Gate* g : nodes_sorted) {
    num.local_of[g] = static_cast<int>(num.global_of.size());
    num.global_of.push_back(g);
  }

  return num;
}

void
encode_subcircuit_local(Subcircuit& sc,
                        const SubcircuitNumbering& num,
                        CnfSink& sink) {
  std::vector<std::vector<int>> clauses;
  clauses.reserve(sc.nodes.size() * 3);

  // In local-variable order, not sc.nodes order: the local numbering is the
  // only order a reader of subcircuit_aig_data can reconstruct, and an LRAT
  // proof's hints index clauses by position, so the emission order has to be
  // one the Lean mirror (Phase B2) can reproduce.
  for(size_t local = static_cast<size_t>(num.ninputs) + 1;
      local < num.global_of.size();
      local++) {
    Gate* g = num.global_of[local];
    int lhs = num.local_of.at(g);
    unsigned ch0 = g->get_ch0();
    unsigned ch1 = g->get_ch1();
    int lit0 = to_local_literal(num, ch0);

    if(ch1 == 1) {
      // Single-input gate (buffer/inverter), mirrors Gate::get_cnf_encoding
      // gate.cpp:174-180.
      clauses.push_back({ -lhs, lit0 });
      clauses.push_back({ lhs, -lit0 });
    } else {
      // Two-input AND gate, mirrors gate.cpp:181-193.
      int lit1 = to_local_literal(num, ch1);
      clauses.push_back({ lhs, -lit0, -lit1 });
      clauses.push_back({ -lhs, lit0 });
      clauses.push_back({ -lhs, lit1 });
    }
  }

  int nvars = static_cast<int>(num.global_of.size()) - 1;
  sink.header(nvars, static_cast<int>(clauses.size()));
  for(auto& c : clauses)
    sink.clause(c.data(), static_cast<int>(c.size()));
}

std::optional<CertifiedGuessProof>
certify_guess_axiom(Subcircuit& sc,
                    const Polynomial& axiom_poly,
                    std::string* reason) {
  return certify_guess_axiom(sc, number_subcircuit(sc), axiom_poly, reason);
}

std::optional<CertifiedGuessProof>
certify_guess_axiom(Subcircuit& sc,
                    SubcircuitNumbering num,
                    const Polynomial& axiom_poly,
                    std::string* reason) {
  auto fail
    = [&](const std::string& why) -> std::optional<CertifiedGuessProof> {
    if(reason)
      *reason = why;
    return std::nullopt;
  };

  // 1. Read exact signed coefficients straight from the axiom -- whatever
  // is being certified here is exactly what write_poly() will serialize
  // into the certificate, with no re-derivation -- and sign-fold each
  // negative-weight term into a positive weight on the negated literal,
  // accumulating the flipped sign into `bias`. This is this encoder's own
  // preprocessing (not pblib's), done once, deliberately simple enough for
  // a Lean mirror (Phase B2) to replicate exactly, with no int64_t
  // narrowing anywhere -- mpz_class throughout, so no coefficient
  // magnitude is ever out of reach.
  struct PosTerm {
    mpz_class weight;// always >= 0
    int32_t lit;      // local var, or its negation
  };
  std::vector<PosTerm> pos_terms;
  mpz_class bias = 0;

  // Also kept, unfolded, purely for Lean-side validation (B2): the exact
  // signed (local var, coeff) pairs and constant this function's own
  // sign-folding was built from, so a from-scratch Lean mirror can redo
  // that same sign-folding itself rather than trusting this file's version
  // of it.
  std::vector<std::pair<int32_t, mpz_class>> raw_terms;
  mpz_class raw_constant = 0;

  for(const auto& [mono, coeff_vec] : axiom_poly.multimod_terms) {
    mpz_class c = coeff_vec.to_mpz();
    if(c == 0)
      continue;

    if(mono.vars.empty()) {
      bias += c;
      raw_constant += c;
      continue;
    }

    Gate* g = mono.vars.front();
    auto it = num.local_of.find(g);
    if(it == num.local_of.end())
      die(err_certify_scope,
          "certify_sat: axiom cites a gate outside the certifying "
          "subcircuit -- caller passed a subcircuit that does not match "
          "the axiom");
    int local = it->second;
    raw_terms.push_back({ local, c });

    if(c > 0) {
      pos_terms.push_back({ c, local });
    } else {
      mpz_class mag;
      mpz_neg(mag.get_mpz_t(), c.get_mpz_t());
      pos_terms.push_back({ mag, -local });
      bias -= mag;// == bias += c
    }
  }

  // We now want: sum(pos_terms) + bias != 0, i.e. sum(pos_terms) != target.
  mpz_class target;
  mpz_neg(target.get_mpz_t(), bias.get_mpz_t());

  mpz_class sum_pos = 0;
  for(const auto& t : pos_terms)
    sum_pos += t.weight;

  // 2. Bit-width: large enough that sum_pos (the max value the positive-
  // weight sum can ever take) is exactly representable, with a one-bit
  // margin. This is a sanity cap, not a scope limit: a legitimate axiom
  // never gets remotely close to it (see certify_sat.hpp).
  constexpr size_t kSanityBitCap = 1'000'000;
  size_t bit_width
    = (sum_pos == 0) ? 1 : mpz_sizeinbase(sum_pos.get_mpz_t(), 2) + 1;
  if(bit_width > kSanityBitCap)
    return fail("sum-of-coefficients bit-width exceeds the sanity cap");
  int B = static_cast<int>(bit_width);

  CollectingCnfSink collector;
  encode_subcircuit_local(sc, num, collector);
  std::vector<std::vector<int>> all_clauses = std::move(collector.clauses);

  int32_t fresh_var = static_cast<int32_t>(num.global_of.size());

  // 3. A genuinely false axiom would put the target outside the range the
  // positive-weight sum can ever reach. That cannot happen for an axiom
  // TalisMan's own search accepted, so treat it exactly like the SAT
  // counterexample below: a loud internal error, never a quiet
  // non-certification.
  if(target < 0 || target > sum_pos)
    die(err_certify_unsound,
        "certify_sat: axiom's constant puts its own weighted sum out of "
        "reach -- the axiom cannot hold, so something upstream produced a "
        "false axiom");

  // 4. A sequential ripple-carry accumulator: process pos_terms one at a
  // time, each rippling its (sign-folded, positive) weight through all B
  // bits of a running accumulator. Deliberately not pblib's bucket/
  // Wallace-tree reduction (whose cross-bucket carry flow is awkward to
  // induct over), and deliberately uniform: one dedicated always-false
  // variable stands in for the accumulator's initial state, an unset
  // weight bit's addend, and each ripple's incoming carry, so *every*
  // (term, bit) step is a full adder allocating exactly two variables.
  // That costs some clauses over special-casing the degenerate steps, but
  // it makes every variable index a closed form of (term, bit) rather than
  // something only the emission order knows -- which is what lets the Lean
  // mirror (Phase B2) state its correctness argument without re-deriving
  // this function's control flow. Same Tseitin gate definitions pblib's own
  // AdderEncoding uses for FA_sum/FA_carry; the "FA_extra" clauses pblib
  // also emits are a solver-performance optimization, logically implied by
  // FA_sum+FA_carry, and are omitted to keep the Lean mirror smaller.
  // Three always-false variables, not one: they stand in for three
  // different roles (the accumulator before any term, an unset weight bit's
  // addend, the carry into bit 0), and a single shared one would put the
  // same variable into two inputs of the same full adder -- producing
  // clauses with repeated and complementary literals, which some LRAT
  // checkers handle differently from ordinary ones. Keeping the roles on
  // distinct variables means every gate sees four distinct variables.
  int32_t false_acc = fresh_var++;
  int32_t false_addend = fresh_var++;
  int32_t false_carry = fresh_var++;
  all_clauses.push_back({ -false_acc });
  all_clauses.push_back({ -false_addend });
  all_clauses.push_back({ -false_carry });

  auto fa_sum = [&](int32_t a, int32_t b, int32_t c) {
    int32_t x = fresh_var++;
    all_clauses.push_back({ a, b, c, -x });
    all_clauses.push_back({ a, -b, -c, -x });
    all_clauses.push_back({ -a, b, -c, -x });
    all_clauses.push_back({ -a, -b, c, -x });
    all_clauses.push_back({ -a, -b, -c, x });
    all_clauses.push_back({ -a, b, c, x });
    all_clauses.push_back({ a, -b, c, x });
    all_clauses.push_back({ a, b, -c, x });
    return x;
  };
  auto fa_carry = [&](int32_t a, int32_t b, int32_t c) {
    int32_t x = fresh_var++;
    all_clauses.push_back({ b, c, -x });
    all_clauses.push_back({ a, c, -x });
    all_clauses.push_back({ a, b, -x });
    all_clauses.push_back({ -b, -c, x });
    all_clauses.push_back({ -a, -c, x });
    all_clauses.push_back({ -a, -b, x });
    return x;
  };

  std::vector<int32_t> acc(B, false_acc);
  for(const auto& t : pos_terms) {
    int32_t carry = false_carry;
    for(int k = 0; k < B; k++) {
      bool w_bit
        = mpz_tstbit(t.weight.get_mpz_t(), static_cast<mp_bitcnt_t>(k));
      int32_t addend = w_bit ? t.lit : false_addend;
      // The sum gate is always allocated (and its clauses emitted) before
      // the carry gate; the Lean mirror reproduces this numbering exactly.
      int32_t s = fa_sum(acc[k], addend, carry);
      int32_t cy = fa_carry(acc[k], addend, carry);
      acc[k] = s;
      carry = cy;
    }
    // carry out of bit B-1 discarded -- safe, since sum_pos < 2^B by
    // construction (bit_width above), so no term's ripple can overflow.
  }

  // 5. "result != target", as one clause over all B bits. No special cases
  // are needed: an always-false accumulator bit is the false variable, and
  // the clause reads it like any other.
  {
    std::vector<int> ne_clause;
    ne_clause.reserve(B);
    for(int k = 0; k < B; k++) {
      bool target_bit
        = mpz_tstbit(target.get_mpz_t(), static_cast<mp_bitcnt_t>(k)) != 0;
      ne_clause.push_back(target_bit ? -acc[k] : acc[k]);
    }
    all_clauses.push_back(ne_clause);
  }

  int total_vars = fresh_var - 1;
  int total_clauses = static_cast<int>(all_clauses.size());

  // 6. Port amulet2/src/sat.cpp's file-write-then-reread trick verbatim:
  // write the CNF to a temp file, then reread it through CaDiCaL's own
  // DIMACS parser rather than incremental add(), so clause ids are
  // guaranteed to equal encoding-order position -- required because
  // verifyCert's LRAT hints are positional references into the CNF list.
  FILE* cnf = tmpfile();
  if(!cnf)
    die(err_certify_tmpfile,
        "certify_sat: cannot open a temporary file for the cnf");

  {
    FileCnfSink sink(cnf);
    sink.header(total_vars, total_clauses);
    for(auto& c : all_clauses)
      sink.clause(c.data(), static_cast<int>(c.size()));
  }

  std::string cnf_dimacs = slurp(cnf);
  rewind(cnf);

  // Constructed and configured while holding cadical_mutex: these
  // certifications run in parallel, and without the lock CaDiCaL <= 3.0.x
  // built with GCC 15 sometimes dropped "lrat" and wrote a DRAT proof (see
  // cadical_lock.hpp). Checking the options makes such a failure explicit.
  std::unique_ptr<CaDiCaL::Solver> solver_ptr;
  {
    std::lock_guard<std::mutex> lock(cadical_mutex);
    solver_ptr = std::make_unique<CaDiCaL::Solver>();
    solver_ptr->set("quiet", 1);
    solver_ptr->set("lrat", 1);
    solver_ptr->set("binary", 0);
    if(solver_ptr->get("lrat") != 1 || solver_ptr->get("binary") != 0)
      die(err_certify_lrat,
          "certify_sat: CaDiCaL did not enable textual LRAT proofs");
  }
  CaDiCaL::Solver& solver = *solver_ptr;

  FILE* proof = tmpfile();
  if(!proof) {
    fclose(cnf);
    die(err_certify_tmpfile,
        "certify_sat: cannot open a temporary file for the LRAT proof");
  }
  solver.trace_proof(proof, "<lrat>");

  int vars_read = 0;
  const char* err = solver.read_dimacs(cnf, "<cnf>", vars_read, 1);
  fclose(cnf);
  if(err)
    die(err_certify_dimacs,
        "certify_sat: cannot read back the generated cnf: %s",
        err);

  int res = solver.solve();
  solver.close_proof_trace();

  if(res != 20) {
    fclose(proof);
    die(err_certify_unsound,
        "certify_sat: certifying re-solve found a counterexample for an "
        "axiom already accepted as correct -- something upstream produced "
        "a false axiom");
  }

  std::string lrat_text = trim_lrat(slurp(proof), total_clauses);
  fclose(proof);

  CertifiedGuessProof result;
  result.cnf_dimacs = std::move(cnf_dimacs);
  result.lrat_proof = std::move(lrat_text);
  result.bit_width = B;
  result.subcircuit_aig_data = aig_string_for(sc, num);
  result.axiom_data = axiom_data_for(raw_terms, raw_constant);
  result.numbering = std::move(num);
  return result;
}

}// namespace talisman
