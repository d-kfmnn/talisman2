/*------------------------------------------------------------------------*/
/*! \file coeff_vec.hpp

  Part of TalisMan
  Copyright(C) 2025 TalisMan-Developers
*/
/*------------------------------------------------------------------------*/
#ifndef TALISMAN_SRC_COEFF_VEC_H_
#define TALISMAN_SRC_COEFF_VEC_H_
/*------------------------------------------------------------------------*/
#include <algorithm>
#include <iostream>
#include <vector>

// gmpxx.h (and so gmp.h) first: FLINT >= 3.4 declares fmpz_get_mpz and
// the other mpz_t functions only if gmp.h was included before its headers.
#include <gmpxx.h>

#include <flint/fmpz.h>
#include <flint/fmpz_vec.h>
#include <nmod.h>

namespace talisman {

extern std::vector<int32_t> PRIMES;
inline std::vector<nmod_t> moduli;

class CoeffVec {

  public:
  std::vector<int32_t> entries;

  static void set_moduli() {
    for(size_t i = 0; i < PRIMES.size(); i++) {
      nmod_t mod;
      nmod_init(&mod, PRIMES[i]);
      moduli.push_back(mod);
    }
  }

  CoeffVec()
    : entries(PRIMES.size(), 0) {}

  explicit CoeffVec(std::vector<int32_t>& vec)
    : entries(std::move(vec)) {}

  // init with 2^e but take entry i mod moduli[i]
  explicit CoeffVec(int32_t e, int sign = 1)
    : entries(PRIMES.size()) {
    for(std::size_t i = 0; i < entries.size(); ++i) {
      entries[i] = static_cast<int32_t>(
        nmod_pow_ui(2UL, static_cast<ulong>(e), moduli[i]));
      entries[i] = sign > 0 ? entries[i] : moduli[i].n - entries[i];
    }
  }

  void set_constant(int32_t c) {
    std::fill(entries.begin(), entries.end(), c);
    if(c < 0) {
      for(size_t i = 0; i < moduli.size(); i++)
        entries[i] += moduli[i].n;
    }
  }

  void set_at_idx(int32_t c, int i) {
    entries[i] = c > 0 ? c : c + moduli[i].n;
  }

  void print() const {
    std::cout << "{";
    for(std::size_t i = 0; i < entries.size(); ++i) {
      std::cout << entries[i];
      if(i + 1 < entries.size())
        std::cout << ", ";
    }
    std::cout << "}";
  }

  bool is_zero() const {
    return std::all_of(
      entries.begin(), entries.end(), [](int32_t x) { return x == 0; });
  }
  bool is_nonzero() const {
    return std::all_of(
      entries.begin(), entries.end(), [](int32_t x) { return x != 0; });
  }

  bool operator==(const CoeffVec& other) const {
    return entries == other.entries;
  }
  bool operator!=(const CoeffVec& other) const { return !(*this == other); }

  CoeffVec operator*(const CoeffVec& other) const {
    CoeffVec res;
    for(size_t i = 0; i < moduli.size(); ++i)
      res.entries[i] = nmod_mul(entries[i], other.entries[i], moduli[i]);
    return res;
  }

  void add_inplace(const CoeffVec& other) {
    for(size_t i = 0; i < moduli.size(); ++i)
      entries[i] = nmod_add(entries[i], other.entries[i], moduli[i]);
  }

  void addmul(const CoeffVec& multiplier, const CoeffVec& other) {
    for(size_t i = 0; i < moduli.size(); i++)
      NMOD_ADDMUL(
        entries[i], multiplier.entries[i], other.entries[i], moduli[i]);
  }

  CoeffVec negate() const {
    CoeffVec res;
    for(size_t i = 0; i < moduli.size(); i++)
      res.entries[i] = nmod_neg(entries[i], moduli[i]);
    return res;
  }

  CoeffVec negdiv(const CoeffVec& other) const {
    CoeffVec res;
    for(size_t i = 0; i < moduli.size(); i++)
      res.entries[i] = nmod_neg(
        nmod_div(entries[i], other.entries[i], moduli[i]), moduli[i]);
    return res;
  }

  CoeffVec operator/(const CoeffVec& other) const {
    CoeffVec res;
    for(size_t i = 0; i < moduli.size(); i++)
      res.entries[i] = nmod_div(entries[i], other.entries[i], moduli[i]);
    return res;
  }

  CoeffVec scalar_mul(ulong c) const {
    CoeffVec res;
    for(size_t i = 0; i < moduli.size(); i++)
      res.entries[i] = nmod_mul(entries[i], c, moduli[i]);
    return res;
  }

  // Reconstructs the unique integer in (-P/2, P/2], P = product(PRIMES),
  // congruent to entries[i] mod PRIMES[i] for every i. Relies on the same
  // "no coefficient exceeds P/2" bound TalisMan's multimodular arithmetic
  // already assumes elsewhere (e.g. minimize_coeffs).
  mpz_class to_mpz() const {
    slong len = static_cast<slong>(entries.size());
    fmpz* mods = _fmpz_vec_init(len);
    fmpz* vals = _fmpz_vec_init(len);
    for(slong i = 0; i < len; i++) {
      fmpz_set_si(mods + i, PRIMES[i]);
      fmpz_set_si(vals + i, entries[i]);
    }
    fmpz_t result;
    fmpz_init(result);
    fmpz_multi_CRT(result, mods, vals, len, /*sign=*/1);

    mpz_t gmp_result;
    mpz_init(gmp_result);
    fmpz_get_mpz(gmp_result, result);
    mpz_class out(gmp_result);

    mpz_clear(gmp_result);
    fmpz_clear(result);
    _fmpz_vec_clear(mods, len);
    _fmpz_vec_clear(vals, len);
    return out;
  }
};

}// namespace talisman

#endif// TALISMAN_SRC_COEFF_VEC_H_
