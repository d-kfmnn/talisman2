/*------------------------------------------------------------------------*/
/*! \file lean_aig_test.cpp
    \brief Standalone smoke test for lean.{hpp,cpp} -- Phase C, C1.

    Pure data-shape validation, no Lean dependency: parses a real -mult-spec
    AIG, builds the whole-circuit AIG string and the partial-product literal
    list, and cross-checks both against independent recomputations straight
    from `gates[]`/`gen_mult_spec_poly`'s own output -- catching an indexing
    or convention bug before it ever reaches the proof layer (the plan's own
    "C++ bugs must never be confused with Lean-mirror bugs" discipline,
    carried over from certify_sat_test.cpp).

    Checks:
      1. every literal talisman_lean_aig_string() emits is in range
         (<= the last allocated gate's own literal -- includes output-buffer
         and partial-product gates, not just the original AIG's own `M`);
      2. its output-literal block equals an independent recomputation of
         each output-buffer gate's own literal;
      3. talisman_lean_pp_string()'s literal set, together with the output
         gates' own literals, accounts for exactly the gate set spec_poly's
         terms cite -- no more, no fewer. (Not a sign-based split: get_terms()
         reduces CoeffVec coefficients to a single int32_t mod one prime, so
         a true negative weight like -2^k can come back as a large *positive*
         residue -- this checks term membership, not coefficient sign.)
      4. (C2's negative path) lpac_all_axioms_lean_checkable correctly
         reports false, naming the right axiom index, once a multi-level
         decomposition axiom has been recorded -- exercised directly here
         (lpac_axiom_for_decomposed) rather than by hunting for a real
         benchmark that reaches decompose_all_gate_polynomials's
         get_dist() > 6 guard.

    Usage:
      lean_aig_test <path-to-aig>

  Part of TalisMan
  Copyright(C) 2025 TalisMan-Developers
*/
/*------------------------------------------------------------------------*/
#include <cstdio>
#include <iostream>
#include <set>
#include <sstream>
#include <string>
#include <vector>

#include "coeff_vec.hpp"
#include "gate.hpp"
#include "lean.hpp"
#include "linpolynomial.hpp"
#include "lpac.hpp"
#include "parser.hpp"
#include "polynomial.hpp"
#include "signal_statistics.hpp"
#include "specpoly.hpp"
#include "thread_pool.hpp"

using namespace talisman;

// Globals that normally live in talisman.cpp -- see certify_sat_test.cpp's
// own copy of this comment; same reasoning applies here.
namespace talisman {
std::vector<int32_t> PRIMES;
std::unique_ptr<BS::thread_pool<BS::none>> pool
  = std::make_unique<BS::thread_pool<BS::none>>(1);
int reduction_strategy = 0;
bool custom_linalg = true;
bool uniform_sampling = true;
}// namespace talisman

static std::vector<unsigned long>
tokenize_uint(const std::string& s) {
  std::vector<unsigned long> out;
  std::istringstream in(s);
  unsigned long x;
  while(in >> x)
    out.push_back(x);
  return out;
}

int
main(int argc, char** argv) {
  if(argc < 2) {
    std::cerr << "usage: " << argv[0] << " <path-to-aig>\n";
    return 2;
  }

  const char* aig_path = argv[1];

  mult_spec = true;
  parse_aig(aig_path);
  init_gates(NN * NN / 4);

  talisman::PRIMES
    = { 65519, 65521, 65537, 65539, 65543, 65551, 65557, 65563 };
  CoeffVec::set_moduli();
  init_two_pow_NN_imgs();

  std::vector<unsigned> pp_lits;
  LinPolynomial spec_poly = gen_mult_spec_poly(&pp_lits);

  const std::string aig_str = talisman_lean_aig_string();
  const std::string pp_str = talisman_lean_pp_string(pp_lits);

  bool ok = true;
  // Every allocated gate (inputs, internal AND gates, output-buffer gates,
  // and -- for -mult-spec -- partial-product gates) has literal <=
  // 2*num_gates; TalisMan's own `M` global covers only the original AIG,
  // not the gates allocated on top of it.
  const unsigned max_lit = 2 * num_gates;

  // --- Check 1: every literal in aig_str is in range ---
  {
    std::vector<unsigned long> toks = tokenize_uint(aig_str);
    for(unsigned long t : toks) {
      if(t > max_lit) {
        std::cerr << "FAIL: aig_str token " << t << " exceeds max literal "
                  << max_lit << "\n";
        ok = false;
      }
    }
  }

  // --- Check 2: output block matches independent recomputation ---
  {
    std::ostringstream expect;
    expect << MM;
    for(unsigned j = 0; j < MM; j++)
      expect << ' ' << gates[M - 1 + j]->get_var();

    // Extract just the output block from aig_str: skip "ninputs nands
    // [rhs0 rhs1]*", i.e. 2 + 2*(num_gates-NN) tokens, then read "nouts
    // [lit]*".
    std::vector<unsigned long> toks = tokenize_uint(aig_str);
    size_t nands = num_gates - NN;
    size_t idx = 2 + 2 * nands;
    std::ostringstream got;
    got << toks[idx];
    for(unsigned j = 0; j < MM; j++)
      got << ' ' << toks[idx + 1 + j];

    if(got.str() != expect.str()) {
      std::cerr << "FAIL: output block mismatch\n  got:    " << got.str()
                << "\n  expect: " << expect.str() << "\n";
      ok = false;
    }
  }

  // --- Check 3: {output gates} union {pp_lits gates} == spec_poly's own
  // cited gate set, exactly ---
  {
    std::set<unsigned> from_pp_str;
    {
      std::vector<unsigned long> toks = tokenize_uint(pp_str);
      for(size_t i = 1; i < toks.size(); i++)
        from_pp_str.insert(static_cast<unsigned>(toks[i]));
    }

    std::set<unsigned> expected_lits = from_pp_str;
    for(unsigned j = 0; j < MM; j++)
      expected_lits.insert(gates[M - 1 + j]->get_var());

    std::set<unsigned> from_spec_poly;
    for(const auto& term : spec_poly.get_terms()) {
      Gate* g = term.first;
      if(g)
        from_spec_poly.insert(g->get_var());
    }

    if(expected_lits != from_spec_poly) {
      std::cerr << "FAIL: {outputs} union {pp_lits} (" << expected_lits.size()
                << " lits) does not match spec_poly's own cited gate set ("
                << from_spec_poly.size() << " lits)\n";
      ok = false;
    }
    if(from_pp_str.size() != static_cast<size_t>(NN) / 2 * (NN / 2)) {
      std::cerr << "FAIL: pp_lits has " << from_pp_str.size()
                << " distinct literals, expected (NN/2)^2 = "
                << (NN / 2 * (NN / 2)) << "\n";
      ok = false;
    }
  }

  // --- Check 4: the decomposition-axiom negative path ---
  {
    lpac_init();
    std::string reason;
    if(!lpac_all_axioms_lean_checkable(&reason)) {
      std::cerr << "FAIL: lpac_all_axioms_lean_checkable reported false "
                   "before any decomposition axiom was recorded ("
                << reason << ")\n";
      ok = false;
    }

    Polynomial dummy_content;
    int decomp_idx = lpac_axiom_for_decomposed(gates[NN], dummy_content);

    bool checkable = lpac_all_axioms_lean_checkable(&reason);
    if(checkable) {
      std::cerr << "FAIL: lpac_all_axioms_lean_checkable reported true "
                   "after a decomposition axiom was recorded\n";
      ok = false;
    } else if(reason.find(std::to_string(decomp_idx)) == std::string::npos) {
      std::cerr << "FAIL: lpac_all_axioms_lean_checkable's reason (\""
                << reason << "\") does not name the offending axiom index "
                << decomp_idx << "\n";
      ok = false;
    }
  }

  bool dump = argc >= 3 && std::string(argv[2]) == "--dump";

  if(ok) {
    std::cout << "OK: " << aig_path << " -- ninputs=" << NN
              << " nands=" << (num_gates - NN) << " nouts=" << MM
              << " pp_terms=" << pp_lits.size() << "\n";
    if(dump) {
      std::cout << "aig_str: " << aig_str << "\n";
      std::cout << "pp_str:  " << pp_str << "\n";
    }
    return 0;
  }
  std::cerr << "aig_str: " << aig_str << "\n";
  std::cerr << "pp_str:  " << pp_str << "\n";
  return 1;
}
