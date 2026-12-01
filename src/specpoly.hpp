/*------------------------------------------------------------------------*/
/*! \file specpolynomial.hpp
    \brief contains the class SpecPolynomial and further functions to
    organize the specification polynomial, such as initializing the polynomial constraints

  Part of TalisMan
  Copyright(C) 2025 TalisMan-Developers
*/
/*------------------------------------------------------------------------*/
#ifndef TALISMAN_SRC_SPECPOLYNOMIAL_H_
#define TALISMAN_SRC_SPECPOLYNOMIAL_H_
/*------------------------------------------------------------------------*/
#include <map>
#include <vector>

#include "gate.hpp"
#include "fast_mod.hpp"
#include "linpolynomial.hpp"
/*------------------------------------------------------------------------*/

namespace talisman {
  int32_t mod_pow2_exponent(int32_t k, int32_t n, int32_t c, bool is_negative = false);

  // pp_lits_out, if non-null, receives one literal per (i,j) partial-product
  // slot, flattened in exactly the order the (i,j) loop below visits them
  // (i descending NN/2-1..0 outer, j descending NN/2-1..0 inner) -- the gate
  // this function actually used for that slot's term, whether the synthetic
  // extension node or a substituted candidate (see the candidate-search loop
  // below). Needed only by the Lean whole-circuit emitter (lean.cpp), which
  // must recover the same (i,j) for each slot to weight it 2^(i+j); the
  // Lean-side ppLayoutOk/specPolyTM iterate this same descending order, not
  // an independently-chosen ascending one. gen_mult_spec_poly's own
  // weighted-sum construction is unaffected by this parameter.
  LinPolynomial gen_mult_spec_poly(std::vector<unsigned>* pp_lits_out = nullptr);
}  // namespace talisman

#endif  // TALISMAN_SRC_SPECPOLYNOMIAL_H_  
