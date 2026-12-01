/*------------------------------------------------------------------------*/
/*! \file lpac.cpp
    \brief LPAC certificate emission -- see lpac.hpp.

  Part of TalisMan
  Copyright(C) 2025 TalisMan-Developers
*/
/*------------------------------------------------------------------------*/
#include "lpac.hpp"

#include <algorithm>
#include <sstream>
#include <unordered_map>
#include <unordered_set>

#include <gmpxx.h>// before FLINT, see coeff_vec.hpp

#include <flint/fmpq.h>

#include "certify_sat.hpp"
#include "signal_statistics.hpp"
#include "thread_pool.hpp"

namespace talisman {

extern std::vector<CoeffVec> two_pow_NN_imgs;// linpolynomial.cpp
using thread_pool = std::unique_ptr<BS::thread_pool<BS::none>>;
extern thread_pool pool;// talisman.cpp

bool certify = false;

namespace {

// idx 1 is reserved for the modulus axiom (2^NN = 0); axioms and steps
// share this one running counter so every citable fact gets a unique slot,
// matching checkCert's single Array-indexed environment.
int next_idx = 2;
constexpr int kModulusAxiomIdx = 1;

std::vector<std::string> axiom_lines;
std::vector<std::string> step_lines;
std::vector<std::string> manifest_lines;

// The steps that derive the multi-level decompositions (see
// lpac_step_for_decomposed), in creation order. They cite only gate axioms
// and each other, so they precede the reduction's steps, and only those the
// reduction uses are written: the decomposition rewrites every gate it can,
// and at sp-ba-cn 1,582 of its 39,875 steps are used, while the others reach
// 161,281 terms.
struct DecompositionStep {
  int idx;
  int p_idx;// the premises: parent's and n's polynomial before
  int q_idx;
  std::string line;
};
std::vector<DecompositionStep> decomposition_steps;

// The polynomial of each gate that the decomposition has rewritten, with the
// index that establishes it; a gate without an entry has its gate axiom.
struct DecomposedPoly {
  int idx;
  Polynomial content;
};
std::unordered_map<const Gate*, DecomposedPoly> decomposed;

std::unordered_map<const Gate*, int> gate_axiom_idx;

Polynomial modulus_axiom_content;// axiom 1's content: the constant 2^NN
Polynomial accumulator;
int accumulator_idx = -1;// the last emitted step, or -1 before the first

// One step covers this many reductions and states the accumulator only at
// its end. A step per reduction made the certificate quadratic -- every step
// restated the whole accumulator, 155 of 167 MB at bp-ar-rc-32 -- and one
// step for the whole derivation would make checkCert's evalCombo, which is
// not tail recursive, recurse once per reduction. This bounds that depth
// and costs one accumulator per 1024 reductions.
constexpr int kReductionsPerStep = 1024;
std::string pending_summands;// " <premise> <cofactor>" for each reduction
int pending_count = 0;       // since the last emitted step

// Phase C bookkeeping -- see lpac.hpp's own comments on the accessors that
// expose this. Not cleared by lpac_flush (only by the next lpac_init), so a
// caller can read it any time after a certify run completes.
std::vector<LpacGuessRecord> guess_records;
int decomposition_axiom_count = 0;
int first_decomposition_idx = -1;
int unverified_guess_count = 0;
int first_unverified_idx = -1;
std::string first_unverified_reason;

// A GUESS axiom whose index and certificate slots are allocated but whose
// certification waits until the derivation is complete -- see
// lpac_axiom_for_guess and finalize_guesses.
struct PendingGuess {
  int idx;
  std::string gate_name;
  Polynomial axiom_poly;
  Subcircuit sc;
  SubcircuitNumbering numbering;
  size_t axiom_slot;   // its entry in axiom_lines
  size_t manifest_slot;// its entry in manifest_lines
  bool integral;       // its coefficients have a small rational form
};
std::vector<PendingGuess> pending_guesses;
std::unordered_set<int> cited_idx;// every premise index some step cites
bool guesses_finalized = false;
int inconsistent_guess_count = 0;// see lpac_note_inconsistent_guess

// GUESS axioms written as d * g for an integer d > 1 (see
// scale_to_integers), with the residues of 1/d: a summand that cites one
// carries its cofactor divided by d, so that the product is still the
// cofactor * g the reduction subtracted.
std::unordered_map<int, CoeffVec> guess_cofactor_scale;

// The part of `sc` the relation `p` depends on: the gates `p` cites and,
// below each node of `sc` among them, the children the encoder reads
// (certify_sat.cpp's encode_subcircuit_local). The other gates of `sc`
// cannot rule out an assignment of these -- each is a function of its
// children -- so `p` holds on the cone exactly if it holds on `sc`. For
// bp-wt-ks the cones have 12% of the AND gates of the subcircuits, which
// shrinks the CNF, the re-solve and the data the Lean check reads.
Subcircuit
cone_of(const Subcircuit& sc, const Polynomial& p) {
  std::unordered_set<Gate*> nodes(sc.nodes.begin(), sc.nodes.end());
  std::unordered_set<Gate*> keep;
  std::vector<Gate*> todo;
  for(const auto& [mono, coeff] : p.multimod_terms)
    for(Gate* g : mono.vars)
      todo.push_back(g);
  while(!todo.empty()) {
    Gate* g = todo.back();
    todo.pop_back();
    if(!keep.insert(g).second || !nodes.contains(g))
      continue;
    todo.push_back(gate(static_cast<int>(g->get_ch0())));
    if(g->get_ch1() != 1)
      todo.push_back(gate(static_cast<int>(g->get_ch1())));
  }

  Subcircuit cone;
  for(Gate* g : sc.nodes)
    if(keep.contains(g))
      cone.nodes.push_back(g);
  for(Gate* g : sc.inputs)
    if(keep.contains(g))
      cone.inputs.push_back(g);
  return cone;
}

// Scales a guess to the integer relation it stands for. The linear algebra
// normalises a guess to leading coefficient 1, so the other coefficients can
// be fractions -- a (7,3) counter yields x + y - 1/2 (u + v + ...) = 0 --
// whose residues CRT alone turns into integers near P/2, P = product(PRIMES):
// a relation that holds modulo P but not over the integers, and so neither
// in the certificate nor for the certifying re-solve. Rational reconstruction
// recovers the fractions; p becomes d * p for the lcm d of their
// denominators. Returns d, or 0, leaving p unchanged, if some coefficient
// has no small rational preimage.
mpz_class
scale_to_integers(Polynomial& p) {
  // a coefficient this small is an integer already, not a fraction mod P
  const mpz_class small = mpz_class(1) << 64;

  fmpz_t modulus, residue, den;
  fmpz_init_set_ui(modulus, 1);
  fmpz_init(residue);
  fmpz_init_set_ui(den, 1);
  for(int32_t prime : PRIMES)
    fmpz_mul_ui(modulus, modulus, static_cast<ulong>(prime));
  fmpq_t q;
  fmpq_init(q);

  bool ok = true;
  for(const auto& [mono, coeff] : p.multimod_terms) {
    mpz_class c = coeff.to_mpz();
    if(abs(c) < small)
      continue;
    fmpz_set_mpz(residue, c.get_mpz_t());
    fmpz_mod(residue, residue, modulus);
    if(!fmpq_reconstruct_fmpz(q, residue, modulus)) {
      ok = false;
      break;
    }
    fmpz_lcm(den, den, fmpq_denref(q));
  }

  mpz_class d = 0;
  if(ok)
    fmpz_get_mpz(d.get_mpz_t(), den);
  fmpq_clear(q);
  fmpz_clear(den);
  fmpz_clear(residue);
  fmpz_clear(modulus);
  if(d <= 1)
    return d;

  Polynomial scaled = p;
  for(auto& [mono, coeff] : scaled.multimod_terms) {
    for(size_t i = 0; i < moduli.size(); i++) {
      ulong di = mpz_fdiv_ui(d.get_mpz_t(), moduli[i].n);
      coeff.entries[i] = static_cast<int32_t>(nmod_mul(
        static_cast<ulong>(coeff.entries[i]), di, moduli[i]));
    }
    if(abs(coeff.to_mpz()) >= small)
      return 0;
  }
  p = std::move(scaled);
  return d;
}

// "<n> [<var>]*", numbering.global_of[1..] as variable numbers (get_var()
// >> 1, matching write_poly's own convention -- this data relates a
// subcircuit-local Poly variable to the whole-circuit Poly variable it
// stands for, not to an Aig literal).
std::string
local_to_global_string(const SubcircuitNumbering& num) {
  std::ostringstream out;
  out << (num.global_of.size() - 1);
  for(size_t k = 1; k < num.global_of.size(); k++)
    out << ' ' << (num.global_of[k]->get_var() >> 1);
  return out.str();
}

// Writes one Poly: <n_nonzero_terms> [<coeff> <k> <var_1> ... <var_k>]*.
void
write_poly(std::ostream& out, const Polynomial& p) {
  std::vector<std::pair<mpz_class, const Monomial*>> terms;
  terms.reserve(p.multimod_terms.size());
  for(const auto& [mono, coeff] : p.multimod_terms) {
    mpz_class c = coeff.to_mpz();
    if(c != 0)
      terms.emplace_back(c, &mono);
  }

  out << ' ' << terms.size();
  for(const auto& [c, mono] : terms) {
    out << ' ' << c.get_str();
    out << ' ' << mono->vars.size();
    for(const Gate* g : mono->vars)
      out << ' ' << (g->get_var() >> 1);
  }
}

// A null cofactor means "1" -- the constant polynomial with a single
// degree-0 term of coefficient 1, matching Reflect.lean's expectation that
// every summand actually multiply something.
void
write_cofactor(std::ostream& out, const Polynomial* cofactor) {
  if(!cofactor) {
    out << " 1 1 0";
    return;
  }
  write_poly(out, *cofactor);
}

// Certification data (subcircuit AIG, axiom poly, LRAT proof) lands in the
// manifest as further single-line `#`-comments -- everything except the
// LRAT proof is already single-line by construction (see certify_sat.hpp's
// serialization formats), but the LRAT proof is CaDiCaL's own multi-line
// text. Escaping its newlines as the two characters `\`+`n` keeps every
// manifest entry one physical line, and drops in unchanged as the body of a
// Lean string literal later -- exactly the escaping TalismanGuessTest.lean's
// hand-embedded certificates already use.
std::string
escape_newlines(const std::string& s) {
  std::string out;
  out.reserve(s.size());
  for(char c : s) {
    if(c == '\n')
      out += "\\n";
    else
      out += c;
  }
  return out;
}

// Certifies the GUESS axioms some step cites and drops the rest from the
// certificate. The reduction stores every proved guess on its gate
// (reduce_by_correct_guesses, check_linpoly_cache) but reduces by only some
// of them; an uncited one is no premise of the derivation, and certifying
// it would only add an LRAT refutation to the generated file. Runs once, on
// the first read of the buffered certificate, when every step -- and so
// every citation -- is known.
void
finalize_guesses() {
  if(guesses_finalized)
    return;
  guesses_finalized = true;

  // The certifications are independent, so they run on the pool -- on one
  // thread they took 6.5 of the 26.7 s of a certifying run on bp-wt-ks. The
  // certificate is filled in afterwards, in creation order.
  std::vector<PendingGuess*> todo;
  for(PendingGuess& pg : pending_guesses)
    if(cited_idx.contains(pg.idx) && pg.integral)
      todo.push_back(&pg);
  std::vector<std::optional<CertifiedGuessProof>> proofs(todo.size());
  std::vector<std::string> reasons(todo.size());
  pool->detach_loop(size_t{ 0 }, todo.size(), [&](size_t i) {
    proofs[i] = certify_guess_axiom(todo[i]->sc,
                                    std::move(todo[i]->numbering),
                                    todo[i]->axiom_poly,
                                    &reasons[i]);
  });
  pool->wait();

  int cited = 0;
  size_t certified_slot = 0;// index into proofs/reasons
  for(PendingGuess& pg : pending_guesses) {
    std::string prefix = "# GUESS axiom " + std::to_string(pg.idx);
    if(!cited_idx.contains(pg.idx)) {
      axiom_lines[pg.axiom_slot].clear();
      manifest_lines[pg.manifest_slot]
        = prefix + " (uncited, dropped): gate=" + pg.gate_name;
      continue;
    }
    cited++;
    if(!pg.integral) {
      manifest_lines[pg.manifest_slot]
        = prefix + " (unverified: its coefficients are no small rationals"
          + "): gate=" + pg.gate_name;
      unverified_guess_count++;
      if(first_unverified_idx == -1) {
        first_unverified_idx = pg.idx;
        first_unverified_reason = "its coefficients are no small rationals";
      }
      continue;
    }
    std::optional<CertifiedGuessProof>& proof = proofs[certified_slot];
    const std::string& reason = reasons[certified_slot];
    certified_slot++;

    if(proof) {
      manifest_lines[pg.manifest_slot]
        = prefix + " (certified): gate=" + pg.gate_name + " bit_width="
          + std::to_string(proof->bit_width) + "\n" + prefix
          + " aig: " + proof->subcircuit_aig_data + "\n" + prefix
          + " poly: " + proof->axiom_data + "\n" + prefix
          + " lrat: " + escape_newlines(proof->lrat_proof);

      guess_records.push_back({ pg.idx,
                                proof->subcircuit_aig_data,
                                proof->axiom_data,
                                local_to_global_string(proof->numbering),
                                proof->lrat_proof });
    } else {
      manifest_lines[pg.manifest_slot] = prefix + " (unverified: " + reason
                                         + "): gate=" + pg.gate_name;

      unverified_guess_count++;
      if(first_unverified_idx == -1) {
        first_unverified_idx = pg.idx;
        first_unverified_reason = reason;
      }
    }
  }

  if(!pending_guesses.empty())
    msg("GUESS axioms: %d of %zu cited, %zu certified",
        cited,
        pending_guesses.size(),
        guess_records.size());
  if(inconsistent_guess_count > 0)
    msg("GUESS candidates dropped, not the same relation at every prime: %d",
        inconsistent_guess_count);
  pending_guesses.clear();
}

void
add_into(Polynomial& acc, const Polynomial& contribution) {
  for(const auto& [mono, coeff] : contribution.multimod_terms) {
    auto it = acc.multimod_terms.find(mono);
    if(it == acc.multimod_terms.end()) {
      acc.multimod_terms.emplace(mono, coeff);
    } else {
      it->second.add_inplace(coeff);
      if(it->second.is_zero())
        acc.multimod_terms.erase(it);
    }
  }
}

// Emits one step for the reductions buffered since the last one: the last
// step (cofactor 1) plus each buffered summand, concluding the accumulator.
// A no-op when nothing is buffered, so calling it again is harmless.
void
emit_step() {
  if(pending_count == 0)
    return;

  int idx = next_idx++;
  std::ostringstream line;
  line << "1 " << idx << ' '
       << pending_count + (accumulator_idx == -1 ? 0 : 1);
  if(accumulator_idx != -1) {
    line << ' ' << accumulator_idx;
    write_cofactor(line, nullptr);
  }
  line << pending_summands;
  write_poly(line, accumulator);
  step_lines.push_back(line.str());

  accumulator_idx = idx;
  pending_summands.clear();
  pending_count = 0;
}

}// namespace

void
lpac_init() {
  next_idx = 2;
  axiom_lines.clear();
  step_lines.clear();
  decomposition_steps.clear();
  decomposed.clear();
  manifest_lines.clear();
  gate_axiom_idx.clear();
  accumulator = Polynomial();
  accumulator_idx = -1;
  pending_summands.clear();
  pending_count = 0;

  guess_records.clear();
  decomposition_axiom_count = 0;
  first_decomposition_idx = -1;
  unverified_guess_count = 0;
  first_unverified_idx = -1;
  first_unverified_reason.clear();
  pending_guesses.clear();
  guess_cofactor_scale.clear();
  cited_idx.clear();
  guesses_finalized = false;
  inconsistent_guess_count = 0;

  modulus_axiom_content = Polynomial();
  Monomial constant_monomial(std::vector<Gate*>{});
  modulus_axiom_content.multimod_terms[constant_monomial] = two_pow_NN_imgs[0];

  std::ostringstream line;
  line << "1 " << kModulusAxiomIdx;
  write_poly(line, modulus_axiom_content);
  axiom_lines.push_back(line.str());
  manifest_lines.push_back("# GATE axiom " + std::to_string(kModulusAxiomIdx)
                           + ": modulus (2^NN = 0)");
}

int
lpac_modulus_axiom_idx() {
  return kModulusAxiomIdx;
}

const Polynomial&
lpac_modulus_axiom_content() {
  return modulus_axiom_content;
}

int
lpac_axiom_for_gate(Gate* g) {
  auto it = gate_axiom_idx.find(g);
  if(it != gate_axiom_idx.end())
    return it->second;

  Polynomial axiom_poly = Polynomial::get_gate_poly(g);
  int idx = next_idx++;
  axiom_poly.set_idx(idx);
  gate_axiom_idx.emplace(g, idx);

  std::ostringstream line;
  line << "1 " << idx;
  write_poly(line, axiom_poly);
  axiom_lines.push_back(line.str());
  manifest_lines.push_back("# GATE axiom " + std::to_string(idx) + ": "
                           + g->get_var_name());
  return idx;
}

int
lpac_axiom_for_decomposed(Gate* g, Polynomial& content) {
  int idx = next_idx++;
  content.set_idx(idx);

  std::ostringstream line;
  line << "1 " << idx;
  write_poly(line, content);
  axiom_lines.push_back(line.str());
  manifest_lines.push_back("# GATE axiom " + std::to_string(idx)
                           + " (multi-level decomposition): "
                           + g->get_var_name());

  decomposition_axiom_count++;
  if(first_decomposition_idx == -1)
    first_decomposition_idx = idx;
  decomposed[g] = { idx, content };

  return idx;
}

void
lpac_note_inconsistent_guess() {
  inconsistent_guess_count++;
}

int
lpac_step_for_decomposed(Gate* parent, Gate* n, Polynomial& content) {
  auto current = [](Gate* g) -> DecomposedPoly {
    auto it = decomposed.find(g);
    if(it != decomposed.end())
      return it->second;
    return { lpac_axiom_for_gate(g), Polynomial::get_gate_poly(g) };
  };
  DecomposedPoly p = current(parent);
  DecomposedPoly q = current(n);

  // the terms of p that contain n, divided by n
  Polynomial cof;
  for(const auto& [mono, coeff] : p.content.multimod_terms) {
    auto at = std::find(mono.vars.begin(), mono.vars.end(), n);
    if(at == mono.vars.end())
      continue;
    std::vector<Gate*> rest(mono.vars.begin(), at);
    rest.insert(rest.end(), at + 1, mono.vars.end());
    CoeffVec c = coeff;
    cof.add_term(Monomial(std::move(rest)), c);
  }
  if(cof.multimod_terms.empty())
    return -1;

  // The step concludes p - cof * q, so content has to be that polynomial.
  // This also catches an int32_t overflow in the decomposition's own
  // IntPolynomial arithmetic, which content is converted from.
  Polynomial residual = (p.content - cof * q.content) - content;
  for(const auto& [mono, coeff] : residual.multimod_terms)
    if(!coeff.is_zero())
      return -1;

  int idx = next_idx++;
  content.set_idx(idx);
  Polynomial minus_cof;
  for(const auto& [mono, coeff] : cof.multimod_terms)
    minus_cof.multimod_terms.emplace(mono, coeff.negate());

  std::ostringstream line;
  line << "1 " << idx << " 2 " << p.idx;
  write_cofactor(line, nullptr);
  line << ' ' << q.idx;
  write_poly(line, minus_cof);
  write_poly(line, content);
  decomposition_steps.push_back({ idx, p.idx, q.idx, line.str() });
  decomposed[parent] = { idx, content };
  return idx;
}

int
lpac_axiom_for_guess(Gate* gate, const LinPolynomial& g, Subcircuit& sc) {
  Polynomial axiom_poly = Polynomial::from_linpoly(g);

  int idx = next_idx++;
  axiom_poly.set_idx(idx);
  mpz_class d = scale_to_integers(axiom_poly);
  if(d > 1) {
    CoeffVec inv;
    for(size_t i = 0; i < moduli.size(); i++)
      inv.entries[i] = static_cast<int32_t>(
        nmod_inv(mpz_fdiv_ui(d.get_mpz_t(), moduli[i].n), moduli[i]));
    guess_cofactor_scale.emplace(idx, std::move(inv));
  }

  std::ostringstream line;
  line << "1 " << idx;
  write_poly(line, axiom_poly);
  axiom_lines.push_back(line.str());
  manifest_lines.emplace_back();// filled by finalize_guesses

  Subcircuit cone = cone_of(sc, axiom_poly);
  SubcircuitNumbering numbering = number_subcircuit(cone);
  pending_guesses.push_back({ idx,
                              gate->get_var_name(),
                              std::move(axiom_poly),
                              std::move(cone),
                              std::move(numbering),
                              axiom_lines.size() - 1,
                              manifest_lines.size() - 1,
                              d != 0 });
  return idx;
}

void
lpac_accumulate(int reducer_idx,
               const Polynomial& reducer,
               const Polynomial* cofactor) {
  add_into(accumulator, cofactor ? (*cofactor * reducer) : reducer);
  cited_idx.insert(reducer_idx);

  std::ostringstream summand;
  summand << ' ' << reducer_idx;
  auto scale = guess_cofactor_scale.find(reducer_idx);
  if(scale == guess_cofactor_scale.end()) {
    write_cofactor(summand, cofactor);
  } else {
    // the axiom is d * reducer, so the cofactor is divided by d
    Polynomial divided = cofactor ? *cofactor : lpac_const_poly(1);
    for(auto& [mono, coeff] : divided.multimod_terms)
      coeff = coeff * scale->second;
    write_cofactor(summand, &divided);
  }
  pending_summands += summand.str();

  if(++pending_count == kReductionsPerStep)
    emit_step();
}

void
lpac_accumulate_scalar(int reducer_idx,
                       const Polynomial& reducer,
                       const CoeffVec& scalar) {
  Polynomial cofactor = lpac_const_poly(scalar);
  lpac_accumulate(reducer_idx, reducer, &cofactor);
}

Polynomial
lpac_const_poly(const CoeffVec& scalar) {
  Polynomial p;
  Monomial constant_monomial(std::vector<Gate*>{});
  p.multimod_terms[constant_monomial] = scalar;
  return p;
}

Polynomial
lpac_const_poly(int32_t scalar) {
  CoeffVec c;
  c.set_constant(scalar);
  return lpac_const_poly(c);
}

std::string
lpac_cert_string(const Polynomial& target) {
  finalize_guesses();
  emit_step();// the reductions since the last full step
  std::ostringstream cert;
  for(const auto& line : axiom_lines)
    if(!line.empty())// a dropped GUESS axiom
      cert << line << ' ';
  cert << "0 ";
  // the decomposition steps the reduction cites, and their premises
  std::unordered_map<int, size_t> step_of;
  for(size_t i = 0; i < decomposition_steps.size(); i++)
    step_of.emplace(decomposition_steps[i].idx, i);
  std::vector<bool> used(decomposition_steps.size(), false);
  std::vector<int> todo(cited_idx.begin(), cited_idx.end());
  while(!todo.empty()) {
    auto it = step_of.find(todo.back());
    todo.pop_back();
    if(it == step_of.end() || used[it->second])
      continue;
    used[it->second] = true;
    todo.push_back(decomposition_steps[it->second].p_idx);
    todo.push_back(decomposition_steps[it->second].q_idx);
  }
  for(size_t i = 0; i < decomposition_steps.size(); i++)
    if(used[i])
      cert << decomposition_steps[i].line << ' ';
  for(const auto& line : step_lines)
    cert << line << ' ';
  cert << "0";
  write_poly(cert, target);
  return cert.str();
}

void
lpac_flush(FILE* file, const Polynomial& target) {
  std::string cert = lpac_cert_string(target);

  for(const auto& line : manifest_lines)
    fprintf(file, "%s\n", line.c_str());
  fprintf(file, "%s\n", cert.c_str());

  axiom_lines.clear();
  step_lines.clear();
  decomposition_steps.clear();
  decomposed.clear();
  manifest_lines.clear();
  gate_axiom_idx.clear();
  accumulator = Polynomial();
  accumulator_idx = -1;
  pending_summands.clear();
  pending_count = 0;
  cited_idx.clear();
}

const std::vector<LpacGuessRecord>&
lpac_guess_records() {
  finalize_guesses();
  return guess_records;
}

const std::vector<std::pair<int, int>>&
lpac_gate_axiom_table() {
  static std::vector<std::pair<int, int>> table;
  table.clear();
  table.reserve(gate_axiom_idx.size());
  for(const auto& [g, idx] : gate_axiom_idx)
    table.emplace_back(idx, g->get_var() >> 1);
  return table;
}

bool
lpac_all_axioms_lean_checkable(std::string* reason) {
  finalize_guesses();
  if(decomposition_axiom_count > 0) {
    if(reason)
      *reason = "multi-level decomposition axiom " +
                std::to_string(first_decomposition_idx) +
                " (of " + std::to_string(decomposition_axiom_count) +
                " total) -- unsupported in Phase C v1, see the plan's "
                "Deferred section";
    return false;
  }
  if(unverified_guess_count > 0) {
    if(reason)
      *reason = "GUESS axiom " + std::to_string(first_unverified_idx) +
                " (of " + std::to_string(unverified_guess_count) +
                " total) unverified: " + first_unverified_reason;
    return false;
  }
  return true;
}

}// namespace talisman
