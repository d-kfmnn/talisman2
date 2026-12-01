/-
Phase E -- flat-string replacement for gaxTM/grecTM's own emission.

`lean.cpp`'s old `lean_gax_string`/`lean_grec_string` built `#[...]` array-
literal *syntax*, one Lean term per axiom index -- fine at 8/10/16-bit
scale, but parser/elaborator recursion depth for `#[...]` is O(element
count), and it blows `maxRecDepth` at 32 bits and up (thousands of gate
axioms; tens of millions at 128 bits). Every other large field in the
generated file (aigDataTM, ppLitsTM, certTM, fileHexTM) never hits this,
because each is ONE flat string literal -- O(1) elaboration depth
regardless of size -- parsed by an ordinary recursive function at
`native_decide` *execution* time, not elaborated as syntax. gaxTM/grecTM
are the only two fields that hadn't yet followed that convention.

`parseGaxTM` needs nothing new: `gaxTM`'s entries are plain Nats (0 =
none), so `tokenizeFast` + a `parseNats`-shaped loop suffices.

`parseGrecTM` is the harder case, because a `GuessRecordTM`'s
`lrat : String` field carries raw multi-line LRAT text with
semantically-significant embedded newlines
(`Std.Tactic.BVDecide.LRAT.Parser`'s `parseActions` requires a real
`'\n'`/`"\r\n"` after each record) -- a single whole-blob `tokenize`
(`String.splitOn " "` + `filterMap String.toInt?`) would silently shred any
token straddling a real newline and misalign every field after it. The fix
is a length-prefixed raw block, `"<n> <n raw bytes>"`, used for
`sub`/`localPoly`/`localToGlobal` *and* `lrat` alike -- not because those
first three need byte-exact treatment (they don't; `Aig.parseAigWith`/
`parsePoly`/`TalismanAlign.parseLocalToGlobalWith` are handed the exact
substrings `lean.cpp` built for them), but because a byte cursor is the only thing that
can find each field's boundary in a blob that also contains `lrat`'s raw
bytes, without re-tokenizing text that isn't safely tokenizable.

A literal, unescaped newline is legal content inside a Lean 4 string
literal and survives verbatim into the `String` value (`strLitFnAux`/
`decodeStrLitAux`: every byte other than `"`/`\` is just pushed through)
-- so `lrat`'s real newlines can sit directly in the flat blob with no
escaping at all, simpler than the old emitter's own `escape_newlines`
step, which this makes unnecessary.
-/
import PacSat.TalismanAlign

namespace PacSat

/-! ### gaxTM: no cursor needed -/

private def parseOptNats : Nat → List Int → Array (Option Nat) → Array (Option Nat)
  | 0, _, acc => acc
  | n+1, a :: ts, acc =>
      parseOptNats n ts (acc.push (if a.toNat = 0 then none else some a.toNat))
  | _+1, [], acc => acc

/-- `"<max_idx> <e_1> ... <e_max_idx>"`; `0` is `none`, anything else is
    `some` that variable. `0` is never a valid variable on a passing check
    (`axiomOkTM`'s `c.ninputs < gv` forces `gv ≥ 1`, `TalismanAxioms.lean`),
    so it is a safe, unambiguous sentinel. -/
def parseGaxTM (s : String) : Array (Option Nat) :=
  match tokenizeFast s with
  | n :: ts => parseOptNats n.toNat ts #[]
  | [] => #[]

/-! ### grecTM: a byte cursor only for finding field boundaries -/

/-- One byte, if there is one and it is the one expected. -/
private def expectTM (b : ByteArray) (i : Nat) (c : Nat) : Option Nat :=
  if h : i < b.size then (if b[i].toNat = c then some (i + 1) else none) else none

private def digitsGoTM (b : ByteArray) : Nat → Nat → Nat → Bool → Option (Nat × Nat)
  | 0, i, acc, seen => if seen then some (acc, i) else none
  | fuel+1, i, acc, seen =>
    if h : i < b.size then
      let n := b[i].toNat
      if 48 ≤ n ∧ n ≤ 57 then digitsGoTM b fuel (i+1) (acc*10 + (n-48)) true
      else if seen then some (acc, i) else none
    else if seen then some (acc, i) else none

private def skipOneSpaceTM (b : ByteArray) (i : Nat) : Nat :=
  if h : i < b.size then (if b[i].toNat = 32 then i + 1 else i) else i

/-- A decimal Nat, skipping at most one leading space -- the emitter
    always separates fields by exactly one space. At least one digit is
    required. -/
private def readNatTM (b : ByteArray) (i : Nat) : Option (Nat × Nat) :=
  digitsGoTM b (b.size + 1) (skipOneSpaceTM b i) 0 false

/-- `<len>` SPACE `<len raw bytes>`, verbatim. The separator before the
    payload is a hard `expectTM`, not `skipOneSpaceTM` -- the boundary is
    unambiguous by construction, not by an accident of what the payload
    itself starts with. -/
private def readBlockTM (b : ByteArray) (i : Nat) : Option (String × Nat) := do
  let (len, i) ← readNatTM b i
  let i ← expectTM b i 32
  if i + len ≤ b.size then
    match String.fromUTF8? (b.extract i (i + len)) with
    | some s => some (s, i + len)
    | none => none
  else none

private def parseGrecEntriesTM (b : ByteArray) :
    Nat → Nat → Array (Option GuessRecordTM) → Option (Array (Option GuessRecordTM) × Nat)
  | 0, i, acc => some (acc, i)
  | n+1, i, acc => do
    let (flag, i) ← readNatTM b i
    if flag = 0 then
      parseGrecEntriesTM b n i (acc.push none)
    else do
      let (idx, i)   ← readNatTM b i
      let (subS, i)  ← readBlockTM b i
      let (polyS, i) ← readBlockTM b i
      let (ltgS, i)  ← readBlockTM b i
      let (lratS, i) ← readBlockTM b i
      let r : GuessRecordTM :=
        { idx := idx, sub := parseAigWith tokenizeFast subS,
          localPoly := (parsePoly (tokenizeFast polyS)).1,
          localToGlobal := parseLocalToGlobalWith tokenizeFast ltgS, lrat := lratS }
      parseGrecEntriesTM b n i (acc.push (some r))

/-- Parse `grecTM`'s flat encoding: `"<max_idx> <entry_1> ... <entry_max_idx>"`,
    one entry per axiom index -- `"0"` for `none`, `"1 <idx> <sub-block>
    <poly-block> <ltg-block> <lrat-block>"` for a certified GUESS axiom.
    `sub`/`localPoly`/`localToGlobal` are parsed by `parseAigWith`/
    `parsePoly`/`parseLocalToGlobalWith` on the exact substring each block
    extracts, with `tokenizeFast` (`Reflect.lean`): one interpreted call per
    number instead of per character, 0.26 instead of 0.92 s for the records
    of `bp-wt-ks`. As for the certificate, what is parsed is checked, so
    soundness does not depend on the tokenizer.

    Any parse failure anywhere -- a malformed blob, a length prefix that
    overruns -- defaults the *whole* array to empty, `Aiger.lean`'s
    `fromFile` convention: sound, not just harmless, since `axiomOkTM`'s
    `none` branch already returns `false` for a missing index
    (`TalismanAxioms.lean:41-50`), so nothing this array fails to
    reconstruct can be cited as satisfied -- a corrupted grecTM blob makes
    `checkAllTM`/`native_decide` fail, it cannot make it wrongly succeed. -/
def parseGrecTM (s : String) : Array (Option GuessRecordTM) :=
  let b := s.toUTF8
  match readNatTM b 0 with
  | none => #[]
  | some (maxIdx, i) =>
    match parseGrecEntriesTM b maxIdx i #[] with
    | some (arr, _) => arr
    | none => #[]

end PacSat
