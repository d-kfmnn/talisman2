/*------------------------------------------------------------------------*/
/*! \file certify_sat_test.cpp
    \brief Standalone smoke test for certify_sat.{hpp,cpp} -- Phase B, B1.

    Not wired into any test framework (none exists in this codebase yet);
    follows the same convention the rest of TalisMan uses, a plain
    executable checked by hand/CI via its exit code and stdout, plus (for
    the "true" mode) an independent, external check of the emitted CNF/LRAT
    pair with drat-trim's lrat-check -- deliberately outside this process,
    so a bug shared between certify_sat.cpp and this test can't hide a real
    unsoundness.

    Loads an AIG (via TalisMan's own AIG-loading pipeline) whose root gate
    is provably identical to some other gate/input `base` in it -- e.g. a
    chain of trivial AND-with-itself gates -- extracts a real Subcircuit
    around the root, and certifies two hand-built linear axioms against it:
      - "true" mode:  root - base = 0   (genuinely holds -- must certify)
      - "false" mode: root + base = 0   (false whenever root=base=1 -- die())

    Usage:
      certify_sat_test <path-to-aig> true|false <root-lit> <base-lit> <depth> [out.cnf out.lrat]

  Part of TalisMan
  Copyright(C) 2025 TalisMan-Developers
*/
/*------------------------------------------------------------------------*/
#include <cstdio>
#include <cstring>
#include <fstream>
#include <iostream>

#include "certify_sat.hpp"
#include "coeff_vec.hpp"
#include "gate.hpp"
#include "linpolynomial.hpp"
#include "parser.hpp"
#include "polynomial.hpp"
#include "signal_statistics.hpp"
#include "subcircuit.hpp"
#include "thread_pool.hpp"

using namespace talisman;

// Globals that normally live in talisman.cpp (excluded from this test
// executable's link since it defines its own main()). Only PRIMES is
// actually exercised by the code paths this test drives; the rest just
// need to exist to satisfy the linker for unrelated code pulled in by
// linking the same source set as the real binary.
namespace talisman {
std::vector<int32_t> PRIMES;
std::unique_ptr<BS::thread_pool<BS::none>> pool
  = std::make_unique<BS::thread_pool<BS::none>>(1);
int reduction_strategy = 0;
bool custom_linalg = true;
bool uniform_sampling = true;
}// namespace talisman

static void
write_file(const std::string& path, const std::string& content) {
  std::ofstream out(path, std::ios::binary);
  out << content;
}

int
main(int argc, char** argv) {
  if(argc < 6) {
    std::cerr << "usage: " << argv[0]
              << " <path-to-aig> true|false <root-lit> <base-lit> <depth> "
                 "[out.cnf out.lrat]\n";
    return 2;
  }

  const char* aig_path = argv[1];
  const std::string mode = argv[2];
  const int root_lit = std::atoi(argv[3]);
  const int base_lit = std::atoi(argv[4]);
  const unsigned depth = static_cast<unsigned>(std::atoi(argv[5]));

  // Minimal init sequence, mirroring talisman.cpp's main() but without the
  // guess-proving/thread-pool machinery this test never touches.
  parse_aig(aig_path);
  init_gates(0);

  talisman::PRIMES
    = { 65519, 65521, 65537, 65539, 65543, 65551, 65557, 65563 };
  CoeffVec::set_moduli();
  init_two_pow_NN_imgs();

  Gate* base = gate(base_lit);
  Gate* root = gate(root_lit);
  if(!base || !root) {
    std::cerr << "root/base literal did not resolve to a gate in this aig\n";
    return 2;
  }

  Subcircuit sc = get_subcircuit(root, depth, true);
  if(sc.nodes.empty()) {
    std::cerr << "get_subcircuit returned an empty subcircuit\n";
    return 2;
  }

  LinPolynomial lp;
  if(mode == "true" || mode == "false") {
    lp.add_term(root, static_cast<int64_t>(1));
    if(mode == "true") {
      lp.add_term(base, static_cast<int64_t>(-1));// root - base = 0 (true)
    } else {
      lp.add_term(base, static_cast<int64_t>(1));// root + base = 0 (false)
    }
  } else if(mode == "multi") {
    // Exercises the full-adder path (a bucket with >=3 same-weight terms),
    // not just the half-adder path the true/false chains above hit. Needs
    // chain4.aig specifically: base=input a (lit 2), and literals 4,6,8,10
    // are a 4-gate chain g1=a,g2=g1,g3=g2,g4=g3 (root should be passed as
    // 10 on the CLI, but this mode ignores root/base and hardcodes the
    // chain's literals directly). Guess: g1+g2+g3+g4 - 4*a = 0 (true, since
    // every gi equals a identically).
    Gate* g1 = gate(4);
    Gate* g2 = gate(6);
    Gate* g3 = gate(8);
    Gate* g4 = gate(10);
    if(!g1 || !g2 || !g3 || !g4) {
      std::cerr << "multi mode requires chain4.aig's exact 5-gate shape\n";
      return 2;
    }
    lp.add_term(g1, static_cast<int64_t>(1));
    lp.add_term(g2, static_cast<int64_t>(1));
    lp.add_term(g3, static_cast<int64_t>(1));
    lp.add_term(g4, static_cast<int64_t>(1));
    lp.add_term(base, static_cast<int64_t>(-4));
  } else {
    std::cerr << "mode must be 'true', 'false', or 'multi'\n";
    return 2;
  }

  Polynomial axiom_poly = Polynomial::from_linpoly(lp);

  std::string reason;
  auto result = certify_guess_axiom(sc, axiom_poly, &reason);

  // The "false" branch is expected to die() from inside certify_guess_axiom
  // (a SAT witness for an axiom this test itself claims is correct) --
  // reaching here at all means that safety net did not fire.
  if(mode == "false") {
    std::cerr << "certify_guess_axiom returned instead of dying on a false "
                 "axiom (result "
              << (result ? "present" : "absent") << ", reason='" << reason
              << "')\n";
    return 3;
  }

  if(!result) {
    std::cerr << "certify_guess_axiom unexpectedly returned nullopt: "
              << reason << '\n';
    return 3;
  }

  std::cout << "certify_guess_axiom: OK, bit_width=" << result->bit_width
            << ", cnf=" << result->cnf_dimacs.size() << " bytes, lrat="
            << result->lrat_proof.size() << " bytes\n";
  std::cout << "aig: " << result->subcircuit_aig_data << '\n';
  std::cout << "axiom: " << result->axiom_data << '\n';

  if(argc >= 8) {
    write_file(argv[6], result->cnf_dimacs);
    write_file(argv[7], result->lrat_proof);
  }

  return 0;
}
