/*------------------------------------------------------------------------*/
/*! \file lean.cpp
    \brief Whole-circuit serialization for the Lean assembly -- see
    lean.hpp.

  Part of TalisMan
  Copyright(C) 2025 TalisMan-Developers
*/
/*------------------------------------------------------------------------*/
#include "lean.hpp"

#include <algorithm>
#include <sstream>
#include <unordered_map>

#include "aig.hpp"
#include "gate.hpp"
#include "lpac.hpp"
#include "signal_statistics.hpp"

namespace talisman {

namespace {

// Local to this file, following certify_sat.cpp's own convention (its own
// err_certify_* codes are file-local too) -- 114 is the next free slot
// after certify_sat.cpp's own 110-113.
constexpr int err_certify_reopen = 114;// could not reopen the input file
constexpr int err_certify_write = 115;// could not write the generated file

// glibc's fprintf family returns (and internally accumulates) the written
// character count as a plain `int`: a single "%s" argument whose own length
// already exceeds INT_MAX (2^31-1) overflows that counter mid-call. Observed
// in practice on a 64-bit design's certTM (a real, correctly-computed 3.53 GB
// string): fprintf silently wrote a corrupted ~2^32-byte file -- a giant
// run of blank padding followed by a truncated tail of the real content --
// and returned -1, rather than writing the exact input or failing loudly.
// Reproduced in isolation with a synthetic buffer of the same size, ruling
// out anything TalisMan-specific: this is a fprintf/vfprintf limitation, not
// a bug in how the certificate itself is built (lpac_cert_string's own
// output was already verified byte-correct before this call). fwrite has no
// such ceiling (its count and return type are both size_t), so every large
// string literal this file embeds goes through it instead -- small
// surrounding syntax (defs, keywords) still uses fprintf, which is safe at
// the sizes those literal pieces actually reach.
void
write_large_string(FILE* file, const std::string& s) {
  if(!s.empty() && fwrite(s.data(), 1, s.size(), file) != s.size())
    die(err_certify_write,
        "failed writing a %zu-byte string literal to the generated Lean "
        "file",
        s.size());
}

// The largest axiom index this run's gate-axiom table or GUESS records
// cite -- gaxTM/grecTM need one array slot per index up to this (index 1,
// the modulus, is handled by axiomOkTM's own `idx = 1` special case, no
// slot needed).
int
max_axiom_idx() {
  int m = 1;
  for(const auto& [idx, var] : lpac_gate_axiom_table())
    m = std::max(m, idx);
  for(const auto& rec : lpac_guess_records())
    m = std::max(m, rec.idx);
  return m;
}

// "<max_idx> <e_1> ... <e_maxIdx>", one decimal per gate-axiom index: the
// axiom's own variable, or 0 for none (including every step index and the
// modulus, which axiomOkTM handles without consulting this array at all).
// 0 is never a valid variable on a passing check (axiomOkTM's
// `c.ninputs < gv` forces `gv >= 1`), so it is a safe, unambiguous
// sentinel. Parsed by PacSat.parseGaxTM -- a flat string, not `#[...]`
// literal syntax, because parser/elaborator recursion depth for `#[...]`
// is O(element count) and blows Lean's maxRecDepth once max_idx reaches
// the thousands (32-bit-and-up designs).
std::string
lean_gax_string() {
  int max_idx = max_axiom_idx();
  std::unordered_map<int, int> table;
  for(const auto& [idx, var] : lpac_gate_axiom_table())
    table[idx] = var;

  std::ostringstream out;
  out << max_idx;
  for(int idx = 1; idx <= max_idx; idx++) {
    auto it = table.find(idx);
    out << ' ' << (it != table.end() ? it->second : 0);
  }
  return out.str();
}

// Writes one length-prefixed raw block: " <n> <n raw bytes>". No escaping
// needed -- the length prefix makes the boundary exact regardless of
// payload content, including raw newlines in LRAT text. Emitter-side
// counterpart of PacSat.TalismanGrecParse's readBlockTM.
void
write_block(std::ostream& out, const std::string& s) {
  out << ' ' << s.size() << ' ' << s;
}

// "<max_idx> <entry_1> ... <entry_maxIdx>": "0" for none, "1 <idx>
// <sub-block> <poly-block> <ltg-block> <lrat-block>" for a certified GUESS
// axiom -- sub/poly/ltg are exactly r.aig/r.poly/r.local_to_global, the
// same substrings the old `#[...]`-embedded literal spliced into
// parseAig/tokenize+parsePoly/parseLocalToGlobal; only their delivery
// changed, from Lean array/struct syntax to a flat string. Parsed by
// PacSat.parseGrecTM. See lean_gax_string's own comment for why a flat
// string, not `#[...]` syntax, is required at scale.
std::string
lean_grec_string() {
  int max_idx = max_axiom_idx();
  std::unordered_map<int, const LpacGuessRecord*> table;
  for(const auto& rec : lpac_guess_records())
    table[rec.idx] = &rec;

  std::ostringstream out;
  out << max_idx;
  for(int idx = 1; idx <= max_idx; idx++) {
    auto it = table.find(idx);
    if(it == table.end()) {
      out << " 0";
      continue;
    }
    const LpacGuessRecord& r = *it->second;
    out << " 1 " << r.idx;
    write_block(out, r.aig);
    write_block(out, r.poly);
    write_block(out, r.local_to_global);
    write_block(out, r.lrat);
  }
  return out.str();
}

}// namespace

// Raw bytes of the input AIGER file, as lower-case hex -- captured
// independently of talisman_lean_aig_string, so the generated proof can
// check the two agree instead of taking the transcription on faith. Ported
// from amulet2/src/lean.cpp's lean_capture_input_file.
static std::string input_file_hex_tm;

void
talisman_lean_capture_input_file(const char* input_name) {
  FILE* file = fopen(input_name, "rb");
  if(!file)
    die(err_certify_reopen,
        "cannot reopen '%s' to capture it for the Lean certificate",
        input_name);

  std::string hex;
  int c;
  static const char digits[] = "0123456789abcdef";
  while((c = fgetc(file)) != EOF) {
    hex += digits[(c >> 4) & 0xf];
    hex += digits[c & 0xf];
  }
  fclose(file);

  input_file_hex_tm = hex;
}

std::string
talisman_lean_aig_string() {
  std::ostringstream out;

  out << NN << ' ' << (num_gates - NN);
  for(unsigned i = NN; i < num_gates; i++) {
    Gate* g = gates[i];
    out << ' ' << g->get_ch0() << ' ' << g->get_ch1();
  }

  out << ' ' << MM;
  for(unsigned j = 0; j < MM; j++)
    out << ' ' << gates[M - 1 + j]->get_var();

  out << ' ' << NN / 2;
  for(unsigned i = 0; i < NN / 2; i++)
    out << ' ' << gates[a0 + i * ainc]->get_var();

  out << ' ' << NN / 2;
  for(unsigned j = 0; j < NN / 2; j++)
    out << ' ' << gates[b0 + j * binc]->get_var();

  return out.str();
}

std::string
talisman_lean_pp_string(const std::vector<unsigned>& pp_lits) {
  std::ostringstream out;
  out << pp_lits.size();
  for(unsigned lit : pp_lits)
    out << ' ' << lit;
  return out.str();
}

// "#[<l_0>, <l_1>, ...]" -- operand bit literals, LSB first, as a Lean array
// literal (NN/2 entries; small enough that `#[...]`'s elaboration depth is no
// concern, unlike gaxTM/grecTM). Same literals talisman_lean_aig_string
// writes into the circuit, which fileMatchesTM checks.
static std::string
lean_bits_literal(unsigned first, unsigned inc) {
  std::ostringstream out;
  out << "#[";
  for(unsigned i = 0; i < NN / 2; i++)
    out << (i ? ", " : "") << gates[first + i * inc]->get_var();
  out << ']';
  return out.str();
}

void
talisman_lean_write_file(FILE* file,
                         const std::vector<unsigned>& pp_lits,
                         const Polynomial& target) {
  std::string aig_data = talisman_lean_aig_string();
  std::string pp_data = talisman_lean_pp_string(pp_lits);
  std::string gax_data = lean_gax_string();
  std::string grec_data = lean_grec_string();
  std::string cert_data = lpac_cert_string(target);

  // Same layout as AMulet2's generated file (amulet2/src/lean.cpp,
  // lean_print_prelude/lean_print_footer): the file's bytes, the operand
  // layout, `original := fromFile ...`, then the data the certificate is
  // about, and one theorem -- the statement AMulet2's file ends in -- closed
  // by one tactic call with one `native_decide` inside.
  fprintf(file,
          "/-\n"
          "  Generated by TalisMan -- do not edit.\n\n"
          "  The circuit is the AIGER file's own bytes. `cert` is about `circuit`,\n"
          "  TalisMan's copy of it with output buffers and partial-product gates\n"
          "  added. `talisman` checks the certificate and its GUESS axioms, and the\n"
          "  copy against the file, in one `native_decide`.\n"
          "-/\n");
  fprintf(file, "import PacSat.TalismanTactic\n\n");
  fprintf(file, "open PacSat\n\n");
  fprintf(file, "namespace Talisman\n\n");

  fprintf(file, "/-! ### The bytes of the file that was read -/\n\n");
  fprintf(file, "def fileHex : String :=\n  \"");
  write_large_string(file, input_file_hex_tm);
  fprintf(file, "\"\n\n");

  fprintf(file,
          "/-! ### The operand layout, which the AIGER format does not "
          "record -/\n\n");
  fprintf(file, "def aBits : Array Nat := %s\n\n",
          lean_bits_literal(a0, ainc).c_str());
  fprintf(file, "def bBits : Array Nat := %s\n\n",
          lean_bits_literal(b0, binc).c_str());

  fprintf(file, "/-! ### The circuit the file describes -/\n\n");
  fprintf(file, "def original : Aig := fromFile fileHex aBits bBits\n\n");

  fprintf(file,
          "/-! ### ... TalisMan's copy of it, with output buffers and "
          "partial-product gates -/\n\n");
  fprintf(file, "def aigData : String :=\n  \"");
  write_large_string(file, aig_data);
  fprintf(file, "\"\n\n");
  fprintf(file, "def circuit : Aig := parseAig aigData\n\n");
  fprintf(file, "def ppLits : Array Nat := parseLocalToGlobal \"");
  write_large_string(file, pp_data);
  fprintf(file, "\"\n\n");

  fprintf(file,
          "/-! ### Which axiom is which gate, and the certified GUESS "
          "axioms -/\n\n");
  fprintf(file, "def gaxData : String :=\n  \"");
  write_large_string(file, gax_data);
  fprintf(file, "\"\n\n");
  fprintf(file, "def gax : Array (Option Nat) := parseGaxTM gaxData\n\n");
  fprintf(file, "def grecData : String :=\n  \"");
  write_large_string(file, grec_data);
  fprintf(file, "\"\n\n");
  fprintf(file,
          "def grec : Array (Option GuessRecordTM) := parseGrecTM "
          "grecData\n\n");

  fprintf(file,
          "/-! ### Certificate, serialised for the reflective checker -/\n\n");
  fprintf(file, "def cert : String :=\n  \"");
  write_large_string(file, cert_data);
  fprintf(file, "\"\n\n");

  fprintf(file, "/-! ### The circuit in the file multiplies -/\n\n");
  fprintf(file,
          "theorem is_multiplier (i : Nat \xe2\x86\x92 Bool) :\n"
          "    (BitVec.ofBoolListLE ((outIdx original).map (original.sig i))).toNat\n"
          "      = (BitVec.ofBoolListLE (original.aBits.toList.map (original.sig i))).toNat\n"
          "        * (BitVec.ofBoolListLE (original.bBits.toList.map (original.sig i))).toNat"
          " := by\n"
          "  talisman circuit gax grec ppLits cert\n\n");
  fprintf(file, "#print axioms is_multiplier\n\n");

  fprintf(file, "end Talisman\n");
}

}// namespace talisman
