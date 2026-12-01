/*------------------------------------------------------------------------*/
/*! \file lean.hpp
    \brief Whole-circuit serialization for the Lean assembly (Phase C).

    Emits TalisMan's own gate array (internal AND gates, output-buffer
    gates, and -- for -mult-spec -- partial-product gates, all uniformly,
    since every one is an ordinary Gate with real (ch0,ch1) children; see
    Polynomial::get_gate_poly, which has no special case for any of them)
    in `amulet2/lean/PacSat/Aig.lean`'s own `parseAig` grammar, so that
    file's existing Aig/wf/denote/sig machinery applies unchanged -- no new
    Lean AIG type is needed for the whole circuit, exactly as none was
    needed for Phase B's per-axiom subcircuits (certify_sat.hpp).

    This file only produces data; it writes nothing to disk and calls no
    Lean machinery. Phase C's actual `.lean` file assembly (C6) is a
    separate, later piece.

  Part of TalisMan
  Copyright(C) 2025 TalisMan-Developers
*/
/*------------------------------------------------------------------------*/
#ifndef TALISMAN_SRC_LEAN_H_
#define TALISMAN_SRC_LEAN_H_
/*------------------------------------------------------------------------*/
#include <cstdio>
#include <string>
#include <vector>

#include "polynomial.hpp"
/*------------------------------------------------------------------------*/

namespace talisman {

// "<ninputs> <nands> [<rhs0> <rhs1>]* <nouts> [<out_literal>]* <na>
// [<aBit_literal>]* <nb> [<bBit_literal>]*" -- PacSat.Aig.parseAig's
// grammar verbatim, over TalisMan's *whole* gate array (gates[NN..
// num_gates-1]: internal AND gates, output-buffer gates, and -- for
// -mult-spec -- partial-product gates, uniformly). Every rhs/output/operand
// entry is a Gate's own literal (Gate::get_var(), already the AIGER literal
// -- confirmed: the constructor sets var = n_ verbatim, and allocate_gates
// always passes an AIGER literal), matching write_poly's own
// `g->get_var() >> 1` convention once halved. Output j's own entry is the
// output-buffer gate's own literal (2*(that gate's variable)), not slit(j)
// -- spec_poly's output terms cite the gate itself (specpoly.cpp), and this
// keeps Aig.wf/layoutOk satisfiable without needing a separate output
// clause the way AMulet2's own outPoly does.
std::string
talisman_lean_aig_string();

// "<n> [<lit>]*" -- the (NN/2)^2 partial-product literals gen_mult_spec_poly
// actually used, one per (i,j) slot, in exactly gen_mult_spec_poly's own
// iteration order (specpoly.hpp's own doc comment on pp_lits_out). Only
// meaningful for -mult-spec; empty otherwise.
std::string
talisman_lean_pp_string(const std::vector<unsigned>& pp_lits);

// Reopens `input_name` and hex-encodes its raw bytes, independent of
// anything TalisMan's own parser made of it (talisman_lean_aig_string), so
// the generated file can check the two agree instead of taking the
// transcription on faith -- ported from amulet2/src/lean.cpp's
// lean_capture_input_file. Unlike that function, this one does not
// self-guard on a Lean-output flag: TalisMan's own convention is for the
// *caller* to decide whether Lean output is wanted (see talisman.cpp's
// certify_lean_file checks), so this captures unconditionally when called.
void
talisman_lean_capture_input_file(const char* input_name);

// Writes the whole `.lean` file to `file`, laid out like AMulet2's: the
// input file's bytes and operand layout, `original := fromFile ...`, the
// whole-circuit AIG, the partial-product literals, the gate-axiom table and
// GUESS-record arrays (lpac.cpp's own C2 bookkeeping --
// lpac_gate_axiom_table(), lpac_guess_records()), the numeric certificate
// (lpac_cert_string(), read-only, called before lpac_flush's own reset), and
// one theorem -- AMulet2's multiplier statement about `original` -- closed by
// the `talisman` tactic in one `native_decide`. Call only after
// lpac_all_axioms_lean_checkable() has confirmed every axiom this run
// produced is Lean-checkable -- this function itself does not check that, it
// only assembles what's buffered.
void
talisman_lean_write_file(FILE* file,
                         const std::vector<unsigned>& pp_lits,
                         const Polynomial& target);

}// namespace talisman

#endif// TALISMAN_SRC_LEAN_H_
