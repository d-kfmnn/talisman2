/*------------------------------------------------------------------------*/
/*! \file cadical_lock.hpp
    \brief Serializes the construction and configuration of CaDiCaL solvers

  CaDiCaL up to 3.0.x rewrites its global option table (Options::table) in
  the constructor of every solver, while Solver::set and Solver::get read
  it, e.g. to clip the value to the bounds of the option. TalisMan creates
  solvers on several threads at once. Compiled with GCC 15, the rewrite
  first zeroes an entry, so a concurrent set("lrat", 1) could be clipped to
  0 and CaDiCaL then wrote a DRAT instead of an LRAT proof (fixed in
  CaDiCaL 3.1.0, commit d492b424). Constructing solvers and setting their
  options while holding this lock avoids the race with every version.

  Part of TalisMan
  Copyright(C) 2025 TalisMan-Developers
*/
/*------------------------------------------------------------------------*/
#ifndef TALISMAN_SRC_CADICAL_LOCK_H_
#define TALISMAN_SRC_CADICAL_LOCK_H_

#include <mutex>

#include <cadical.hpp>

namespace talisman {

inline std::mutex cadical_mutex;

// A new solver, constructed while holding cadical_mutex.
inline CaDiCaL::Solver*
new_cadical_solver() {
  std::lock_guard<std::mutex> lock(cadical_mutex);
  return new CaDiCaL::Solver;
}

}// namespace talisman

#endif// TALISMAN_SRC_CADICAL_LOCK_H_
