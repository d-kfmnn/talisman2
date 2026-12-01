/-
TalisMan's GUESS axioms, and the SAT refutation that backs each one.

TalisMan2 (the multimodular sibling of AMulet) reduces a specification
polynomial using linear identities it *guesses* per subcircuit and then proves
with a SAT call.  Its LPAC certificate records each such identity as an axiom,
and until now that axiom was simply asserted: the SAT call left no trace.

This file is the checking side of the trace.  For one GUESS axiom, TalisMan
emits three things -- the subcircuit as an `Aig`, the axiom as a `Poly` over
that subcircuit's local variables, and an LRAT refutation -- and what is
refuted is the CNF built here: the subcircuit's Tseitin clauses, plus an adder
network computing the axiom's own weighted sum, plus one clause saying that sum
differs from what the axiom claims.  Unsatisfiable means no assignment makes
the axiom's polynomial nonzero, i.e. the axiom holds.

The checking is `bv_decide`'s, reused exactly as `Sat.lean` reuses it:

```lean
Std.Tactic.BVDecide.Reflect.verifyCert   : CNF Nat → String → Bool
Std.Tactic.BVDecide.Reflect.verifyCert_correct
  : ∀ cnf cert, verifyCert cnf cert = true → cnf.Unsat
```

As there, the CNF built here does not need to be *proved* to match the one
TalisMan handed CaDiCaL: an LRAT proof's hints index clauses by position, so a
mismatch makes the check fail rather than succeed wrongly.  What does need
proving is the other direction -- that an unsatisfiable CNF really does mean
the axiom vanishes.

**Numbering.**  Unlike `Sat.lean`, the CNF variable of a subcircuit gate is its
local AIG variable *directly*, with no shift: TalisMan's encoder special-cases a
single-input (buffer) gate rather than routing it through an always-true
literal, so the subcircuit half never needs to name AIGER's constant.  Local
variables `1 … ninputs` are the subcircuit's boundary inputs and `ninputs+1 …`
its gates, in a topological order the emitter chose so every gate's children
have smaller variables -- exactly the layout `Aig` already assumes.  Then comes
one always-false variable, and after it the adder's variables, two per
(term, bit) step.

**Why the adder is uniform.**  Every step is a full adder, even where an input
is statically false (the accumulator before any term has touched a bit, an
unset weight bit, the carry into bit 0).  Specialising those steps would save
clauses but make each variable's index depend on the emission order; keeping
them uniform makes every index a closed form of (term, bit), which is what lets
the correctness argument below talk about the network without re-deriving the
emitter's control flow.

**Scope.**  The theorem proved here is about the subcircuit and its own local
variables.  Carrying it up to the whole circuit's valuation -- the `σ` that
`ReflectSound`'s `checkCert_sound` quantifies over -- additionally needs the
fact that this subcircuit, as extracted, really computes what those global
gates compute, which is the same kind of "the emitted data reproduces what it
claims" step `alignOk`/`align_denote` discharge for AMulet's own substitution.
That belongs to whatever eventually assembles TalisMan's whole certificate;
this file deliberately stops at the reusable per-axiom fact.
-/
import PacSat.Aig
import PacSat.ReflectSound
import PacSat.Sat
import Std.Tactic.BVDecide.Reflect

namespace PacSat

open Std.Sat

/-! ### Literals

A subcircuit gate's CNF literal is its local AIG variable, negated when the
AIGER literal's low bit is set.  `Sat.lean`'s `alit` shifts by one to make room
for a constant variable; TalisMan's subcircuit encoding has none, so this does
not shift. -/

/-- CNF literal of an AIGER literal, under TalisMan's local numbering. -/
def slit (l : Nat) : Int :=
  if l % 2 = 0 then ((l / 2 : Nat) : Int) else -((l / 2 : Nat) : Int)

/-! ### The subcircuit's clauses

Mirrors `certify_sat.cpp`'s `encode_subcircuit_local`: three clauses for a
two-input AND gate, two for a single-input one (whose second child is AIGER's
constant-true literal 1, which the emitter recognises rather than encodes). -/

/-- The clauses defining AND node `k` of the subcircuit. -/
def gateInts (c : Aig) (k : Nat) : List (List Int) :=
  if (andAt c k).2 = 1 then
    [[-((c.ninputs + 1 + k : Nat) : Int), slit (andAt c k).1],
     [((c.ninputs + 1 + k : Nat) : Int), -slit (andAt c k).1]]
  else
    [[((c.ninputs + 1 + k : Nat) : Int), -slit (andAt c k).1, -slit (andAt c k).2],
     [-((c.ninputs + 1 + k : Nat) : Int), slit (andAt c k).1],
     [-((c.ninputs + 1 + k : Nat) : Int), slit (andAt c k).2]]

/-- Every gate's clauses, in local-variable order -- the order the emitter
    writes them, and the only one a reader of the AIG data can reconstruct. -/
def subcircuitInts (c : Aig) : List (List Int) :=
  (List.range c.ands.size).flatMap (gateInts c)

/-! ### Sign folding

A negative coefficient `-w` on literal `x` is `w` on `¬x` less `w`; the `less
w` goes into a bias, and the target the accumulator is compared against is the
negated bias.  So every weight the adder sees is positive. -/

/-- The positive-weight terms and the bias, from the axiom's coefficients.  A
    linear term's monomial is a single local variable; the constant term's is
    empty. -/
def signFold : Poly → List (Int × Int) × Int
  | [] => ([], 0)
  | (c, m) :: p =>
    let (ts, bias) := signFold p
    match m with
    | [] => (ts, bias + c)
    | v :: _ =>
      if 0 < c then ((c, (v : Int)) :: ts, bias)
      else ((-c, -(v : Int)) :: ts, bias + c)

/-- Sum of the (positive) weights: the largest value the accumulator can
    take. -/
def weightSum (ts : List (Int × Int)) : Int := (ts.map Prod.fst).sum

/-- Bit width: enough for `weightSum` with a bit to spare, matching
    `certify_sat.cpp`'s `mpz_sizeinbase(sum_pos, 2) + 1`. -/
def bitWidth (s : Int) : Nat := if s ≤ 0 then 1 else s.toNat.log2 + 2

/-- The axiom is linear: every monomial is a single variable or empty.  True of
    every GUESS axiom by construction, and checked rather than assumed. -/
def isLinear (p : Poly) : Bool := p.all (fun t => t.2.length ≤ 1)

/-! ### The adder network

Variables, all closed forms of (term, bit): `falseVar` is the always-false one,
then two per step, the sum gate before the carry gate. -/

/-- Three always-false variables, right after the subcircuit's own: one per
    role (the accumulator before any term, an unset weight bit's addend, the
    carry into bit 0).  Three rather than one so that no full adder ever
    receives the same variable on two of its inputs, which would give it
    clauses with repeated and complementary literals. -/
def falseAcc (c : Aig) : Int := ((c.M : Nat) : Int)
def falseAddend (c : Aig) : Int := falseAcc c + 1
def falseCarry (c : Aig) : Int := falseAcc c + 2

/-- The first adder variable. -/
def adderBase (c : Aig) : Int := falseAcc c + 3

/-- Sum gate of term `t`, bit `k`. -/
def sumVar (base : Int) (width t k : Nat) : Int :=
  base + 2 * ((t * width + k : Nat) : Int)

/-- Carry gate of term `t`, bit `k`. -/
def carryVar (base : Int) (width t k : Nat) : Int := sumVar base width t k + 1

/-- Accumulator bit `k` before term `t`: always-false before any term has run,
    otherwise the previous term's sum gate. -/
def accVar (fa base : Int) (width t k : Nat) : Int :=
  match t with
  | 0 => fa
  | t'+1 => sumVar base width t' k

/-- Carry into bit `k` of term `t`'s ripple: always-false at bit 0, otherwise
    the previous bit's carry gate. -/
def carryInVar (fc base : Int) (width t k : Nat) : Int :=
  match k with
  | 0 => fc
  | k'+1 => carryVar base width t k'

/-- Addend bit `k` of weight `w` on literal `lit`: the literal where the weight
    has that bit, always-false where it does not. -/
def addendVar (fb : Int) (w lit : Int) (k : Nat) : Int :=
  if Nat.testBit w.toNat k then lit else fb

/-- `x ↔ a XOR b XOR c`. -/
def faSumInts (a b c x : Int) : List (List Int) :=
  [[a, b, c, -x], [a, -b, -c, -x], [-a, b, -c, -x], [-a, -b, c, -x],
   [-a, -b, -c, x], [-a, b, c, x], [a, -b, c, x], [a, b, -c, x]]

/-- `x ↔ majority a b c`. -/
def faCarryInts (a b c x : Int) : List (List Int) :=
  [[b, c, -x], [a, c, -x], [a, b, -x], [-b, -c, x], [-a, -c, x], [-a, -b, x]]

/-- One (term, bit) step: the sum gate's clauses, then the carry gate's. -/
def stepInts (fa fb fc base : Int) (width : Nat) (w lit : Int) (t k : Nat) :
    List (List Int) :=
  let a := accVar fa base width t k
  let b := addendVar fb w lit k
  let cin := carryInVar fc base width t k
  faSumInts a b cin (sumVar base width t k) ++
    faCarryInts a b cin (carryVar base width t k)

/-- Every step, term-major then bit-minor, as the emitter writes them. -/
def adderInts (fa fb fc base : Int) (width : Nat) (ts : List (Int × Int)) :
    List (List Int) :=
  (List.range ts.length).flatMap fun t =>
    (List.range width).flatMap fun k =>
      stepInts fa fb fc base width (ts.getD t (0, 0)).1 (ts.getD t (0, 0)).2 t k

/-- "the accumulator differs from the target", one literal per bit.  No special
    cases: a bit no term ever reached is the always-false variable, read like
    any other. -/
def neInts (fa base : Int) (width n : Nat) (target : Int) : List Int :=
  (List.range width).map fun k =>
    let r := accVar fa base width n k
    if Nat.testBit target.toNat k then -r else r

/-! ### Everything together -/

/-- The DIMACS integers of the whole CNF: the subcircuit, the always-false
    unit, the adder network, and the disequality clause. -/
def guessInts (c : Aig) (p : Poly) : List (List Int) :=
  subcircuitInts c
    ++ [[-falseAcc c], [-falseAddend c], [-falseCarry c]]
    ++ adderInts (falseAcc c) (falseAddend c) (falseCarry c) (adderBase c)
         (bitWidth (weightSum (signFold p).1)) (signFold p).1
    ++ [neInts (falseAcc c) (adderBase c) (bitWidth (weightSum (signFold p).1))
         (signFold p).1.length (-(signFold p).2)]

/-- The CNF TalisMan handed CaDiCaL for this axiom. -/
def guessCnf (c : Aig) (p : Poly) : CNF Nat :=
  { clauses := ((guessInts c p).map (fun cl => cl.map dlit)).toArray }

/-! ### Semantics of the encoding

One assignment, read straight off the subcircuit and the arithmetic the adder
is supposed to be doing.  Every clause is then a rearrangement of a gate's
defining equation, of what an always-false variable means, or -- the last one
-- of the assumption that the axiom fails. -/

/-- Value of local variable `v` in the subcircuit. -/
def bval (c : Aig) (i : Nat → Bool) (v : Nat) : Bool := c.denote i (2 * v)

/-- Value of a folded literal: a local variable, negated where the folding
    flipped it. -/
def litVal (c : Aig) (i : Nat → Bool) (l : Int) : Bool :=
  if 0 < l then bval c i l.natAbs else !(bval c i l.natAbs)

/-- What term `t` contributes to the sum. -/
def contribNat (c : Aig) (i : Nat → Bool) (ts : List (Int × Int)) (t : Nat) : Nat :=
  if litVal c i (ts.getD t (0, 0)).2 then (ts.getD t (0, 0)).1.toNat else 0

/-- The sum of the first `t` terms' contributions. -/
def partialSum (c : Aig) (i : Nat → Bool) (ts : List (Int × Int)) : Nat → Nat
  | 0 => 0
  | t+1 => partialSum c i ts t + contribNat c i ts t

/-- The accumulator after `t` terms, as a bit vector. -/
def accBV (w : Nat) (c : Aig) (i : Nat → Bool) (ts : List (Int × Int)) (t : Nat) :
    BitVec w :=
  BitVec.ofNat w (partialSum c i ts t)

/-- Term `t`'s contribution, as a bit vector. -/
def conBV (w : Nat) (c : Aig) (i : Nat → Bool) (ts : List (Int × Int)) (t : Nat) :
    BitVec w :=
  BitVec.ofNat w (contribNat c i ts t)

theorem accBV_succ (w : Nat) (c : Aig) (i : Nat → Bool) (ts : List (Int × Int))
    (t : Nat) : accBV w c i ts (t+1) = accBV w c i ts t + conBV w c i ts t := by
  simp [accBV, conBV, partialSum, BitVec.ofNat_add]

/-- The value the assignment gives DIMACS variable `v`: a subcircuit gate's own
    value, `false` for the three always-false variables, and for an adder
    variable the bit of the running sum, or the carry, that it stands for. -/
def varVal (c : Aig) (p : Poly) (i : Nat → Bool) (v : Nat) : Bool :=
  let ts := (signFold p).1
  let w := bitWidth (weightSum ts)
  if v < c.M then bval c i v
  else if v < c.M + 3 then false
  else
    let d := v - (c.M + 3)
    let t := (d / 2) / w
    let k := (d / 2) % w
    if d % 2 = 0 then (accBV w c i ts (t+1)).getLsbD k
    else BitVec.carry (k+1) (accBV w c i ts t) (conBV w c i ts t) false

/-- The same, as a `Std.Sat` assignment, which numbers variables from 0 where
    DIMACS numbers them from 1. -/
def gasn (c : Aig) (p : Poly) (i : Nat → Bool) (j : Nat) : Bool :=
  varVal c p i (j + 1)

theorem evalDlit_pos_var (c : Aig) (p : Poly) (i : Nat → Bool) {v : Nat} (hv : 0 < v) :
    evalDlit (gasn c p i) ((v : Nat) : Int) = varVal c p i v := by
  unfold evalDlit gasn
  rw [show ((v : Nat) : Int).natAbs - 1 = v - 1 by simp,
      decide_eq_true (by exact_mod_cast hv : (0 : Int) < ((v : Nat) : Int)),
      show v - 1 + 1 = v by omega]
  cases varVal c p i v <;> rfl

theorem evalDlit_neg_var (c : Aig) (p : Poly) (i : Nat → Bool) {v : Nat} (hv : 0 < v) :
    evalDlit (gasn c p i) (-((v : Nat) : Int)) = !(varVal c p i v) := by
  rw [evalDlit_neg _ (by exact_mod_cast hv.ne' : ((v : Nat) : Int) ≠ 0),
      evalDlit_pos_var c p i hv]

/-! ### Reading the assignment at each kind of variable -/

/-- The adder's variables, as naturals: `sumVar`/`carryVar` cast. -/
theorem sumVar_cast (c : Aig) (width t k : Nat) :
    sumVar (adderBase c) width t k = ((c.M + 3 + 2 * (t * width + k) : Nat) : Int) := by
  simp [sumVar, adderBase, falseAcc]

theorem carryVar_cast (c : Aig) (width t k : Nat) :
    carryVar (adderBase c) width t k
      = ((c.M + 3 + 2 * (t * width + k) + 1 : Nat) : Int) := by
  rw [carryVar, sumVar_cast]
  push_cast
  ring

theorem varVal_false_acc (c : Aig) (p : Poly) (i : Nat → Bool) :
    varVal c p i c.M = false := by
  simp [varVal]

theorem varVal_false_addend (c : Aig) (p : Poly) (i : Nat → Bool) :
    varVal c p i (c.M + 1) = false := by
  simp [varVal]

theorem varVal_false_carry (c : Aig) (p : Poly) (i : Nat → Bool) :
    varVal c p i (c.M + 2) = false := by
  simp [varVal]

theorem varVal_gate (c : Aig) (p : Poly) (i : Nat → Bool) {v : Nat} (h : v < c.M) :
    varVal c p i v = bval c i v := by
  simp [varVal, h]

theorem div_mod_recover {W t k : Nat} (hw : k < W) :
    (t * W + k) / W = t ∧ (t * W + k) % W = k := by
  have hW : 0 < W := Nat.lt_of_le_of_lt (Nat.zero_le _) hw
  constructor
  · rw [Nat.mul_comm, Nat.mul_add_div hW, Nat.div_eq_of_lt hw, Nat.add_zero]
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hw]

theorem varVal_sum (c : Aig) (p : Poly) (i : Nat → Bool) {width t k : Nat}
    (hw : k < width) (hwidth : width = bitWidth (weightSum (signFold p).1)) :
    varVal c p i (c.M + 3 + 2 * (t * width + k))
      = (accBV width c i (signFold p).1 (t+1)).getLsbD k := by
  subst hwidth
  obtain ⟨hdiv, hmodw⟩ := div_mod_recover (W := bitWidth (weightSum (signFold p).1)) (t := t) hw
  have h1 : ¬ (c.M + 3 + 2 * (t * bitWidth (weightSum (signFold p).1) + k) < c.M) := by omega
  have h2 : ¬ (c.M + 3 + 2 * (t * bitWidth (weightSum (signFold p).1) + k) < c.M + 3) := by omega
  simp only [varVal, h1, h2, if_false]
  have hd : c.M + 3 + 2 * (t * bitWidth (weightSum (signFold p).1) + k) - (c.M + 3)
      = 2 * (t * bitWidth (weightSum (signFold p).1) + k) := by omega
  rw [hd]
  have hhalf : 2 * (t * bitWidth (weightSum (signFold p).1) + k) / 2
      = t * bitWidth (weightSum (signFold p).1) + k := by omega
  have hmod2 : 2 * (t * bitWidth (weightSum (signFold p).1) + k) % 2 = 0 := by omega
  simp only [hhalf, hmod2, hdiv, hmodw]
  simp

theorem varVal_carry (c : Aig) (p : Poly) (i : Nat → Bool) {width t k : Nat}
    (hw : k < width) (hwidth : width = bitWidth (weightSum (signFold p).1)) :
    varVal c p i (c.M + 3 + 2 * (t * width + k) + 1)
      = BitVec.carry (k+1) (accBV width c i (signFold p).1 t)
          (conBV width c i (signFold p).1 t) false := by
  subst hwidth
  obtain ⟨hdiv, hmodw⟩ := div_mod_recover (W := bitWidth (weightSum (signFold p).1)) (t := t) hw
  have h1 : ¬ (c.M + 3 + 2 * (t * bitWidth (weightSum (signFold p).1) + k) + 1 < c.M) := by omega
  have h2 : ¬ (c.M + 3 + 2 * (t * bitWidth (weightSum (signFold p).1) + k) + 1 < c.M + 3) := by
    omega
  simp only [varVal, h1, h2, if_false]
  have hd : c.M + 3 + 2 * (t * bitWidth (weightSum (signFold p).1) + k) + 1 - (c.M + 3)
      = 2 * (t * bitWidth (weightSum (signFold p).1) + k) + 1 := by omega
  rw [hd]
  have hhalf : (2 * (t * bitWidth (weightSum (signFold p).1) + k) + 1) / 2
      = t * bitWidth (weightSum (signFold p).1) + k := by omega
  have hmod2 : (2 * (t * bitWidth (weightSum (signFold p).1) + k) + 1) % 2 = 1 := by omega
  simp only [hhalf, hmod2, hdiv, hmodw]
  norm_num


/-! ### What each input of an adder step evaluates to -/

/-- Every variable an axiom cites is one of the subcircuit's own.  Checked, not
    assumed: the axiom is data. -/
def varsOk (c : Aig) (p : Poly) : Bool :=
  p.all fun t => t.2.all fun v => 0 < v && v < c.M

theorem evalDlit_litVal (c : Aig) (p : Poly) (i : Nat → Bool) {l : Int}
    (hne : l ≠ 0) (hlt : l.natAbs < c.M) :
    evalDlit (gasn c p i) l = litVal c i l := by
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hv : 0 < l.natAbs := by omega
    have hrepr : l = -((l.natAbs : Nat) : Int) := by omega
    have h1 : evalDlit (gasn c p i) l = !(varVal c p i l.natAbs) := by
      conv_lhs => rw [hrepr]
      exact evalDlit_neg_var c p i hv
    rw [h1, varVal_gate c p i hlt, litVal, if_neg (by omega : ¬ (0 < l))]
  · have hv : 0 < l.natAbs := by omega
    have hrepr : l = ((l.natAbs : Nat) : Int) := by omega
    have h1 : evalDlit (gasn c p i) l = varVal c p i l.natAbs := by
      conv_lhs => rw [hrepr]
      exact evalDlit_pos_var c p i hv
    rw [h1, varVal_gate c p i hlt, litVal, if_pos hpos]

theorem accBV_zero_bit (w : Nat) (c : Aig) (i : Nat → Bool) (ts : List (Int × Int))
    (k : Nat) : (accBV w c i ts 0).getLsbD k = false := by
  simp [accBV, partialSum]

/-- The accumulator input of step `(t, k)` evaluates to the accumulator's bit. -/
theorem accVar_val (c : Aig) (p : Poly) (i : Nat → Bool) {width t k : Nat}
    (hw : k < width) (hwidth : width = bitWidth (weightSum (signFold p).1)) :
    evalDlit (gasn c p i) (accVar (falseAcc c) (adderBase c) width t k)
      = (accBV width c i (signFold p).1 t).getLsbD k := by
  cases t with
  | zero =>
    simp only [accVar, falseAcc]
    have hM : 0 < c.M := by rw [Aig.M]; omega
    rw [evalDlit_pos_var c p i hM, varVal_false_acc, accBV_zero_bit]
  | succ t' =>
    simp only [accVar]
    rw [sumVar_cast, evalDlit_pos_var c p i (by omega), varVal_sum c p i hw hwidth]

/-- The carry input of step `(t, k)` evaluates to the carry into bit `k`. -/
theorem carryInVar_val (c : Aig) (p : Poly) (i : Nat → Bool) {width t k : Nat}
    (hw : k < width) (hwidth : width = bitWidth (weightSum (signFold p).1)) :
    evalDlit (gasn c p i) (carryInVar (falseCarry c) (adderBase c) width t k)
      = BitVec.carry k (accBV width c i (signFold p).1 t)
          (conBV width c i (signFold p).1 t) false := by
  cases k with
  | zero =>
    simp only [carryInVar, falseCarry, falseAcc]
    have hM : 0 < c.M + 2 := by omega
    rw [show ((c.M : Nat) : Int) + 2 = ((c.M + 2 : Nat) : Int) by push_cast; ring,
        evalDlit_pos_var c p i hM, varVal_false_carry]
    simp [BitVec.carry, Nat.mod_one]
  | succ k' =>
    simp only [carryInVar]
    rw [carryVar_cast, evalDlit_pos_var c p i (by omega),
        varVal_carry c p i (by omega) hwidth]

/-- The addend input of a step evaluates to the contribution's bit. -/
theorem addendVar_val (c : Aig) (p : Poly) (i : Nat → Bool) (w lit : Int)
    {width k : Nat} (hw : k < width) (hne : lit ≠ 0) (hlt : lit.natAbs < c.M) :
    evalDlit (gasn c p i) (addendVar (falseAddend c) w lit k)
      = (BitVec.ofNat width (if litVal c i lit then w.toNat else 0)).getLsbD k := by
  have hM : 0 < c.M + 1 := by omega
  simp only [addendVar, BitVec.getLsbD_ofNat, decide_eq_true hw, Bool.true_and]
  by_cases hbit : Nat.testBit w.toNat k
  · rw [if_pos hbit, evalDlit_litVal c p i hne hlt]
    by_cases hl : litVal c i lit <;> simp [hl, hbit]
  · rw [if_neg hbit, falseAddend, falseAcc,
      show ((c.M : Nat) : Int) + 1 = ((c.M + 1 : Nat) : Int) by push_cast; ring,
      evalDlit_pos_var c p i hM, varVal_false_addend]
    by_cases hl : litVal c i lit <;> simp [hl, hbit]


/-! ### Every clause holds

Each adder clause is a rearrangement of its gate's defining equation, each
subcircuit clause of an AND node's, and the last one of the assumption that the
axiom fails. -/

theorem faSumInts_sat (asn : Nat → Bool) {a b c x : Int}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hx : x ≠ 0)
    (heq : evalDlit asn x =
      (evalDlit asn a ^^ (evalDlit asn b ^^ evalDlit asn c))) :
    ∀ cl ∈ faSumInts a b c x, cl.any (evalDlit asn) = true := by
  intro cl hcl
  simp only [faSumInts, List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.any_cons, List.any_nil, Bool.or_false,
      evalDlit_neg asn ha, evalDlit_neg asn hb, evalDlit_neg asn hc,
      evalDlit_neg asn hx, heq] <;>
    cases evalDlit asn a <;> cases evalDlit asn b <;> cases evalDlit asn c <;> rfl

theorem faCarryInts_sat (asn : Nat → Bool) {a b c x : Int}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hx : x ≠ 0)
    (heq : evalDlit asn x =
      Bool.atLeastTwo (evalDlit asn a) (evalDlit asn b) (evalDlit asn c)) :
    ∀ cl ∈ faCarryInts a b c x, cl.any (evalDlit asn) = true := by
  intro cl hcl
  simp only [faCarryInts, List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.any_cons, List.any_nil, Bool.or_false,
      evalDlit_neg asn ha, evalDlit_neg asn hb, evalDlit_neg asn hc,
      evalDlit_neg asn hx, heq, Bool.atLeastTwo] <;>
    cases evalDlit asn a <;> cases evalDlit asn b <;> cases evalDlit asn c <;> rfl

/-- Every child literal a gate names is a real signal, never AIGER's constant
    `0`, and a second child is either the constant-true `1` the emitter
    special-cases or a real signal too.  Checked, not assumed. -/
def childrenOk (c : Aig) : Bool :=
  (List.range c.ands.size).all fun k =>
    decide (2 ≤ (andAt c k).1) &&
      (decide ((andAt c k).2 = 1) || decide (2 ≤ (andAt c k).2))

theorem childrenOk_fst {c : Aig} (h : childrenOk c = true) {k : Nat}
    (hk : k < c.ands.size) : 2 ≤ (andAt c k).1 := by
  simp only [childrenOk, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Bool.or_eq_true] at h
  exact (h k (List.mem_range.2 hk)).1

theorem childrenOk_snd {c : Aig} (h : childrenOk c = true) {k : Nat}
    (hk : k < c.ands.size) : (andAt c k).2 = 1 ∨ 2 ≤ (andAt c k).2 := by
  simp only [childrenOk, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Bool.or_eq_true] at h
  exact (h k (List.mem_range.2 hk)).2

theorem slit_ne_zero {l : Nat} (h : 2 ≤ l) : slit l ≠ 0 := by
  unfold slit
  have : 1 ≤ l / 2 := by omega
  split <;> omega

/-- A child literal evaluates to what the subcircuit computes for it. -/
theorem evalDlit_slit (c : Aig) (p : Poly) (i : Nat → Bool) {l : Nat}
    (h2 : 2 ≤ l) (hl : l < 2 * c.M) :
    evalDlit (gasn c p i) (slit l) = c.denote i l := by
  have hhalf : 0 < l / 2 := by omega
  have hlt : l / 2 < c.M := by omega
  unfold slit
  by_cases he : l % 2 = 0
  · rw [if_pos he, evalDlit_pos_var c p i hhalf, varVal_gate c p i hlt, bval,
        show 2 * (l / 2) = l by omega]
  · rw [if_neg he, evalDlit_neg_var c p i hhalf, varVal_gate c p i hlt, bval,
        Aig.denote_odd c i (by omega : l % 2 = 1),
        show 2 * (l / 2) = l - 1 by omega]

/-- Every subcircuit clause holds. -/
theorem gateInts_sat (c : Aig) (p : Poly) (i : Nat → Bool) (hwf : c.wf = true)
    (hch : childrenOk c = true) {k : Nat} (hk : k < c.ands.size) :
    ∀ cl ∈ gateInts c k, cl.any (evalDlit (gasn c p i)) = true := by
  obtain ⟨h0, h1⟩ := Aig.wf_and c hwf k hk
  have hbd : andAt c k = c.ands[k] := andAt_eq c hk
  have hlhs : 0 < c.ninputs + 1 + k := by omega
  have hMlt : c.ninputs + 1 + k < c.M := by rw [Aig.M]; omega
  have hfst2 : 2 ≤ (andAt c k).1 := childrenOk_fst hch hk
  have hfstlt : (andAt c k).1 < 2 * c.M := by
    rw [hbd] at *; rw [Aig.M]; omega
  have hnode : c.denote i (2 * (c.ninputs + 1 + k))
      = (c.denote i (andAt c k).1 && c.denote i (andAt c k).2) := by
    rw [hbd]; exact Aig.denote_and c i k hk h0 h1
  have hlhsval : evalDlit (gasn c p i) ((c.ninputs + 1 + k : Nat) : Int)
      = c.denote i (2 * (c.ninputs + 1 + k)) := by
    rw [evalDlit_pos_var c p i hlhs, varVal_gate c p i hMlt, bval]
  have hlhsne : (((c.ninputs + 1 + k : Nat) : Int)) ≠ 0 := by
    exact_mod_cast hlhs.ne'
  intro cl hcl
  rw [gateInts] at hcl
  split at hcl
  · -- single-input gate: its second child is the constant true
    rename_i hone
    have hsnd : c.denote i (andAt c k).2 = true := by rw [hone]; simp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
    have hfstval := evalDlit_slit c p i hfst2 hfstlt
    rcases hcl with rfl | rfl <;>
      simp only [List.any_cons, List.any_nil, Bool.or_false,
        evalDlit_neg _ hlhsne, evalDlit_neg _ (slit_ne_zero hfst2),
        hlhsval, hfstval, hnode, hsnd] <;>
      cases c.denote i (andAt c k).1 <;> rfl
  · -- two-input AND gate
    rename_i hone
    have hsnd2 : 2 ≤ (andAt c k).2 := (childrenOk_snd hch hk).resolve_left hone
    have hsndlt : (andAt c k).2 < 2 * c.M := by
      rw [hbd] at *; rw [Aig.M]; omega
    have hfstval := evalDlit_slit c p i hfst2 hfstlt
    have hsndval := evalDlit_slit c p i hsnd2 hsndlt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl <;>
      simp only [List.any_cons, List.any_nil, Bool.or_false,
        evalDlit_neg _ hlhsne, evalDlit_neg _ (slit_ne_zero hfst2),
        evalDlit_neg _ (slit_ne_zero hsnd2),
        hlhsval, hfstval, hsndval, hnode] <;>
      cases c.denote i (andAt c k).1 <;> cases c.denote i (andAt c k).2 <;> rfl


/-! ### The adder steps

Two facts from core's bit-vector development do the work: `getLsbD_add` says a
sum's bit is the exclusive-or of the two operand bits and the carry, and
`carry_succ` says the next carry is their majority.  Those are exactly the two
gates of a full adder, so each step's clauses hold by definition of the values
the assignment gives its variables. -/

theorem accVar_ne_zero (c : Aig) (width t k : Nat) :
    accVar (falseAcc c) (adderBase c) width t k ≠ 0 := by
  cases t with
  | zero => simp only [accVar, falseAcc]; have : 0 < c.M := by rw [Aig.M]; omega
            exact_mod_cast this.ne'
  | succ t' => rw [accVar, sumVar_cast]; exact_mod_cast (by omega : c.M + 3 + 2 * (t' * width + k) ≠ 0)

theorem carryInVar_ne_zero (c : Aig) (width t k : Nat) :
    carryInVar (falseCarry c) (adderBase c) width t k ≠ 0 := by
  cases k with
  | zero => simp only [carryInVar, falseCarry, falseAcc]
            have : 0 < c.M := by rw [Aig.M]; omega
            omega
  | succ k' => rw [carryInVar, carryVar_cast]
               exact_mod_cast (by omega : c.M + 3 + 2 * (t * width + k') + 1 ≠ 0)

theorem addendVar_ne_zero (c : Aig) {w lit : Int} (hne : lit ≠ 0) (k : Nat) :
    addendVar (falseAddend c) w lit k ≠ 0 := by
  unfold addendVar
  split
  · exact hne
  · simp only [falseAddend, falseAcc]
    have : 0 < c.M := by rw [Aig.M]; omega
    omega

theorem sumVar_ne_zero (c : Aig) (width t k : Nat) :
    sumVar (adderBase c) width t k ≠ 0 := by
  rw [sumVar_cast]; exact_mod_cast (by omega : c.M + 3 + 2 * (t * width + k) ≠ 0)

theorem carryVar_ne_zero (c : Aig) (width t k : Nat) :
    carryVar (adderBase c) width t k ≠ 0 := by
  rw [carryVar_cast]
  exact_mod_cast (by omega : c.M + 3 + 2 * (t * width + k) + 1 ≠ 0)

theorem conBV_eq (width : Nat) (c : Aig) (i : Nat → Bool) (ts : List (Int × Int))
    (t : Nat) :
    conBV width c i ts t
      = BitVec.ofNat width
          (if litVal c i (ts.getD t (0, 0)).2 then (ts.getD t (0, 0)).1.toNat else 0) :=
  rfl

/-- Every clause of one adder step holds. -/
theorem stepInts_sat (c : Aig) (p : Poly) (i : Nat → Bool) {width t k : Nat}
    (hw : k < width) (hwidth : width = bitWidth (weightSum (signFold p).1))
    (hne : ((signFold p).1.getD t (0, 0)).2 ≠ 0)
    (hlt : ((signFold p).1.getD t (0, 0)).2.natAbs < c.M) :
    ∀ cl ∈ stepInts (falseAcc c) (falseAddend c) (falseCarry c) (adderBase c) width
             ((signFold p).1.getD t (0, 0)).1 ((signFold p).1.getD t (0, 0)).2 t k,
      cl.any (evalDlit (gasn c p i)) = true := by
  set ts := (signFold p).1 with hts
  have hA := accVar_val c p i (width := width) (t := t) (k := k) hw hwidth
  have hC := carryInVar_val c p i (width := width) (t := t) (k := k) hw hwidth
  have hB := addendVar_val c p i (ts.getD t (0, 0)).1 (ts.getD t (0, 0)).2
    (width := width) (k := k) hw hne hlt
  rw [← conBV_eq width c i ts t] at hB
  have hsum : evalDlit (gasn c p i) (sumVar (adderBase c) width t k)
      = (evalDlit (gasn c p i) (accVar (falseAcc c) (adderBase c) width t k) ^^
         (evalDlit (gasn c p i)
             (addendVar (falseAddend c) (ts.getD t (0, 0)).1 (ts.getD t (0, 0)).2 k) ^^
           evalDlit (gasn c p i)
             (carryInVar (falseCarry c) (adderBase c) width t k))) := by
    rw [hA, hB, hC, sumVar_cast, evalDlit_pos_var c p i (by omega),
        varVal_sum c p i hw hwidth, accBV_succ, BitVec.getLsbD_add hw]
  have hcarry : evalDlit (gasn c p i) (carryVar (adderBase c) width t k)
      = Bool.atLeastTwo
          (evalDlit (gasn c p i) (accVar (falseAcc c) (adderBase c) width t k))
          (evalDlit (gasn c p i)
            (addendVar (falseAddend c) (ts.getD t (0, 0)).1 (ts.getD t (0, 0)).2 k))
          (evalDlit (gasn c p i)
            (carryInVar (falseCarry c) (adderBase c) width t k)) := by
    rw [hA, hB, hC, carryVar_cast, evalDlit_pos_var c p i (by omega),
        varVal_carry c p i hw hwidth, BitVec.carry_succ]
  intro cl hcl
  rw [stepInts, List.mem_append] at hcl
  rcases hcl with hcl | hcl
  · exact faSumInts_sat _ (accVar_ne_zero c width t k) (addendVar_ne_zero c hne k)
      (carryInVar_ne_zero c width t k) (sumVar_ne_zero c width t k) hsum cl hcl
  · exact faCarryInts_sat _ (accVar_ne_zero c width t k) (addendVar_ne_zero c hne k)
      (carryInVar_ne_zero c width t k) (carryVar_ne_zero c width t k) hcarry cl hcl


/-! ### The accumulator never overflows

`bitWidth` was chosen so the sum of all the (positive) weights fits, and the
running sum is bounded by that, so the bit vector really does hold the integer
the axiom is about. -/

/-- The weights, as naturals. -/
def weightSumNat (ts : List (Int × Int)) : Nat := (ts.map (fun x => x.1.toNat)).sum

/-- The running sum, taken over an explicit prefix. -/
def sumOf (c : Aig) (i : Nat → Bool) : List (Int × Int) → Nat
  | [] => 0
  | (w, l) :: ts => (if litVal c i l then w.toNat else 0) + sumOf c i ts

theorem sumOf_le (c : Aig) (i : Nat → Bool) (ts : List (Int × Int)) :
    sumOf c i ts ≤ weightSumNat ts := by
  induction ts with
  | nil => simp [sumOf, weightSumNat]
  | cons hd tl ih =>
    simp only [sumOf, weightSumNat, List.map_cons, List.sum_cons]
    have : (if litVal c i hd.2 then hd.1.toNat else 0) ≤ hd.1.toNat := by
      split <;> omega
    calc (if litVal c i hd.2 then hd.1.toNat else 0) + sumOf c i tl
        ≤ hd.1.toNat + sumOf c i tl := by omega
      _ ≤ hd.1.toNat + weightSumNat tl := by omega
    
theorem sumOf_append_single (c : Aig) (i : Nat → Bool) (l : List (Int × Int))
    (x : Int × Int) :
    sumOf c i (l ++ [x]) = sumOf c i l + (if litVal c i x.2 then x.1.toNat else 0) := by
  induction l with
  | nil => simp [sumOf]
  | cons hd tl ih => simp only [List.cons_append, sumOf, ih]; omega

theorem weightSumNat_take_le (ts : List (Int × Int)) (n : Nat) :
    weightSumNat (ts.take n) ≤ weightSumNat ts := by
  induction n generalizing ts with
  | zero => simp [weightSumNat]
  | succ n ih =>
    cases ts with
    | nil => simp
    | cons hd tl =>
      simp only [List.take_succ_cons, weightSumNat, List.map_cons, List.sum_cons]
      have := ih (ts := tl)
      simp only [weightSumNat] at this
      omega

theorem partialSum_eq_sumOf (c : Aig) (i : Nat → Bool) (ts : List (Int × Int)) :
    ∀ n, partialSum c i ts n = sumOf c i (ts.take n) := by
  intro n
  induction n with
  | zero => simp [partialSum, sumOf]
  | succ n ih =>
    rw [partialSum, ih]
    by_cases hn : n < ts.length
    · rw [List.take_add_one, List.getElem?_eq_getElem hn]
      simp only [Option.toList_some]
      rw [sumOf_append_single]
      congr 1
      simp [contribNat, List.getD, List.getElem?_eq_getElem hn]
    · rw [List.take_add_one, List.getElem?_eq_none (by omega)]
      simp only [Option.toList_none, List.append_nil]
      have : contribNat c i ts n = 0 := by
        simp [contribNat, List.getD, List.getElem?_eq_none (by omega : ts.length ≤ n)]
      omega

theorem partialSum_le (c : Aig) (i : Nat → Bool) (ts : List (Int × Int)) (n : Nat) :
    partialSum c i ts n ≤ weightSumNat ts := by
  rw [partialSum_eq_sumOf]
  exact le_trans (sumOf_le c i _) (weightSumNat_take_le ts n)


theorem weightSum_nonneg (ts : List (Int × Int)) (hpos : ∀ x ∈ ts, 0 ≤ x.1) :
    0 ≤ weightSum ts := by
  induction ts with
  | nil => simp [weightSum]
  | cons hd tl ih =>
    have hhd : 0 ≤ hd.1 := hpos hd (List.mem_cons_self ..)
    have htl := ih (fun x hx => hpos x (List.mem_cons_of_mem _ hx))
    simp only [weightSum, List.map_cons, List.sum_cons] at *
    omega

theorem weightSum_toNat (ts : List (Int × Int)) (hpos : ∀ x ∈ ts, 0 ≤ x.1) :
    (weightSum ts).toNat = weightSumNat ts := by
  induction ts with
  | nil => simp [weightSum, weightSumNat]
  | cons hd tl ih =>
    have hhd : 0 ≤ hd.1 := hpos hd (List.mem_cons_self ..)
    have htl : ∀ x ∈ tl, 0 ≤ x.1 := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    have hsum : 0 ≤ weightSum tl := weightSum_nonneg tl htl
    have hih := ih htl
    simp only [weightSum, weightSumNat, List.map_cons, List.sum_cons] at *
    omega

/-- Every weight the folding produces is non-negative. -/
theorem signFold_pos (p : Poly) : ∀ x ∈ (signFold p).1, 0 ≤ x.1 := by
  induction p with
  | nil => simp [signFold]
  | cons hd tl ih =>
    intro x hx
    obtain ⟨cc, m⟩ := hd
    cases m with
    | nil => simp only [signFold] at hx; exact ih x hx
    | cons v m' =>
      simp only [signFold] at hx
      by_cases hc : 0 < cc
      · rw [if_pos hc] at hx
        rcases List.mem_cons.1 hx with rfl | hx'
        · exact le_of_lt hc
        · exact ih x hx'
      · rw [if_neg hc] at hx
        rcases List.mem_cons.1 hx with rfl | hx'
        · simpa using (by omega : (0 : Int) ≤ -cc)
        · exact ih x hx'

/-- The accumulator is wide enough for every value the sum can take. -/
theorem lt_two_pow_bitWidth (ts : List (Int × Int)) (hpos : ∀ x ∈ ts, 0 ≤ x.1) :
    weightSumNat ts < 2 ^ bitWidth (weightSum ts) := by
  rw [← weightSum_toNat ts hpos]
  unfold bitWidth
  by_cases h : weightSum ts ≤ 0
  · rw [if_pos h]
    have : (weightSum ts).toNat = 0 := by omega
    rw [this]; norm_num
  · rw [if_neg h]
    have hne : (weightSum ts).toNat ≠ 0 := by omega
    have hlt : (weightSum ts).toNat < 2 ^ ((weightSum ts).toNat.log2 + 1) :=
      (Nat.log2_lt hne).mp (by omega)
    have hmono : (2 : Nat) ^ ((weightSum ts).toNat.log2 + 1)
        ≤ 2 ^ ((weightSum ts).toNat.log2 + 2) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

/-! ### The axiom, as an integer

`evalPoly` over the subcircuit's own Boolean valuation is exactly the folded
sum plus the bias -- so the axiom vanishes precisely when the accumulator lands
on the target. -/

theorem evalPoly_signFold {S : Type} [CommRing S] (c : Aig) (i : Nat → Bool)
    (p : Poly) (hlin : isLinear p = true) (hvars : varsOk c p = true) :
    evalPoly (fun v => (β (bval c i v) : S)) p
      = (((sumOf c i (signFold p).1 : Nat) : Int) + (signFold p).2 : Int) := by
  induction p with
  | nil => simp [signFold, sumOf]
  | cons hd tl ih =>
    obtain ⟨cc, m⟩ := hd
    simp only [isLinear, List.all_cons, Bool.and_eq_true] at hlin
    simp only [varsOk, List.all_cons, Bool.and_eq_true] at hvars
    have hih := ih hlin.2 hvars.2
    cases m with
    | nil =>
      simp only [signFold, evalPoly_cons', evalMono_nil, mul_one, hih]
      push_cast
      ring
    | cons v m' =>
      have hm' : m' = [] := by
        have h1 := hlin.1
        simp only [decide_eq_true_eq, List.length_cons] at h1
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hm'
      have hv0 : 0 < v := by
        have h2 := hvars.1
        simp only [List.all_cons, List.all_nil, Bool.and_eq_true, Bool.and_true,
          decide_eq_true_eq] at h2
        omega
      have hvi : (0 : Int) < ((v : Nat) : Int) := by exact_mod_cast hv0
      simp only [signFold, evalPoly_cons', evalMono_cons, evalMono_nil, mul_one]
      by_cases hc : 0 < cc
      · have hmax : max cc 0 = cc := max_eq_left (le_of_lt hc)
        simp only [if_pos hc, sumOf, litVal, if_pos hvi, Int.natAbs_natCast, hih]
        cases hb : bval c i v
        · norm_num [β]
          try ring
        · norm_num [β, hmax]
          try ring
      · have hmax : max (-cc) 0 = -cc := max_eq_left (by omega)
        have hneg : ¬ (0 : Int) < -((v : Nat) : Int) := by omega
        simp only [if_neg hc, sumOf, litVal, if_neg hneg, hih,
          show (-((v : Nat) : Int)).natAbs = v by simp]
        cases hb : bval c i v
        · norm_num [β, hmax]
          try ring
        · norm_num [β]
          try ring

/-! ### The disequality clause

The one clause that says the accumulator missed the target.  It holds because
the two really do differ: the accumulator holds the axiom's own weighted sum,
the axiom is assumed not to vanish, and both sides fit the chosen width. -/

theorem partialSum_length (c : Aig) (i : Nat → Bool) (ts : List (Int × Int)) :
    partialSum c i ts ts.length = sumOf c i ts := by
  rw [partialSum_eq_sumOf, List.take_length]

theorem neInts_sat (c : Aig) (p : Poly) (i : Nat → Bool)
    (h0 : 0 ≤ -(signFold p).2)
    (hle : -(signFold p).2 ≤ weightSum (signFold p).1)
    (hne : sumOf c i (signFold p).1 ≠ (-(signFold p).2).toNat) :
    (neInts (falseAcc c) (adderBase c) (bitWidth (weightSum (signFold p).1))
      (signFold p).1.length (-(signFold p).2)).any (evalDlit (gasn c p i)) = true := by
  set ts := (signFold p).1 with hts
  set width := bitWidth (weightSum ts) with hwidth
  set n := ts.length with hn
  set Sv := partialSum c i ts n with hSv
  set T := (-(signFold p).2).toNat with hT
  have hpos := signFold_pos p
  have hbound := lt_two_pow_bitWidth ts hpos
  have hSlt : Sv < 2 ^ width := lt_of_le_of_lt (partialSum_le c i ts n) hbound
  have hTlt : T < 2 ^ width := by
    have hT_le : T ≤ (weightSum ts).toNat := by omega
    rw [weightSum_toNat ts hpos] at hT_le
    exact lt_of_le_of_lt hT_le hbound
  by_contra hcon
  have hall : ∀ k, k < width →
      (accBV width c i ts n).getLsbD k = Nat.testBit T k := by
    intro k hk
    have hmem : (if Nat.testBit T k then -(accVar (falseAcc c) (adderBase c) width n k)
        else accVar (falseAcc c) (adderBase c) width n k) ∈
        neInts (falseAcc c) (adderBase c) width n (-(signFold p).2) := by
      rw [neInts]
      exact List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩
    have hfalse : evalDlit (gasn c p i)
        (if Nat.testBit T k then -(accVar (falseAcc c) (adderBase c) width n k)
         else accVar (falseAcc c) (adderBase c) width n k) = false := by
      by_contra hx
      exact hcon (List.any_eq_true.2 ⟨_, hmem, by simpa using hx⟩)
    have hav := accVar_val c p i (width := width) (t := n) (k := k) hk hwidth
    by_cases hb : Nat.testBit T k
    · rw [if_pos hb] at hfalse
      rw [evalDlit_neg _ (accVar_ne_zero c width n k), hav] at hfalse
      simp only [Bool.not_eq_false'] at hfalse
      rw [hts]
      simp [hfalse, hb]
    · rw [if_neg hb] at hfalse
      rw [hav] at hfalse
      rw [hts]
      simp [hfalse, hb]
  have hbits : ∀ k, Nat.testBit Sv k = Nat.testBit T k := by
    intro k
    by_cases hk : k < width
    · have := hall k hk
      rwa [accBV, BitVec.getLsbD_ofNat, decide_eq_true hk, Bool.true_and, ← hSv] at this
    · rw [Nat.testBit_lt_two_pow
            (lt_of_lt_of_le hSlt (Nat.pow_le_pow_right (by norm_num) (by omega))),
          Nat.testBit_lt_two_pow
            (lt_of_lt_of_le hTlt (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  exact hne (by rw [← partialSum_length c i ts, ← hn, ← hSv]; exact Nat.eq_of_testBit_eq hbits)


/-! ### Every clause of the encoding holds -/

/-- Every literal the folding produces names one of the subcircuit's own
    variables. -/
theorem signFold_lits (c : Aig) (p : Poly) (hvars : varsOk c p = true) :
    ∀ x ∈ (signFold p).1, x.2 ≠ 0 ∧ x.2.natAbs < c.M := by
  induction p with
  | nil => simp [signFold]
  | cons hd tl ih =>
    intro x hx
    obtain ⟨cc, m⟩ := hd
    simp only [varsOk, List.all_cons, Bool.and_eq_true] at hvars
    have ihtl := ih hvars.2
    cases m with
    | nil => simp only [signFold] at hx; exact ihtl x hx
    | cons v m' =>
      have hv : 0 < v ∧ v < c.M := by
        have h2 := hvars.1
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h2
        exact ⟨h2.1.1, h2.1.2⟩
      simp only [signFold] at hx
      by_cases hc : 0 < cc
      · rw [if_pos hc] at hx
        rcases List.mem_cons.1 hx with rfl | hx'
        · refine ⟨by simp; omega, ?_⟩
          simpa using hv.2
        · exact ihtl x hx'
      · rw [if_neg hc] at hx
        rcases List.mem_cons.1 hx with rfl | hx'
        · refine ⟨by simp; omega, ?_⟩
          simpa using hv.2
        · exact ihtl x hx'

theorem falseVar_unit_sat (c : Aig) (p : Poly) (i : Nat → Bool) {v : Nat}
    (hv : v = c.M ∨ v = c.M + 1 ∨ v = c.M + 2) :
    evalDlit (gasn c p i) (-((v : Nat) : Int)) = true := by
  have hpos : 0 < v := by rw [Aig.M] at hv; omega
  rw [evalDlit_neg_var c p i hpos]
  rcases hv with rfl | rfl | rfl
  · rw [varVal_false_acc]; rfl
  · rw [varVal_false_addend]; rfl
  · rw [varVal_false_carry]; rfl
  
/-- Every clause of the encoding holds under the assignment the subcircuit and
    the axiom's own arithmetic induce. -/
theorem guessInts_sat (c : Aig) (p : Poly) (i : Nat → Bool) (hwf : c.wf = true)
    (hvars : varsOk c p = true) (hch : childrenOk c = true)
    (h0 : 0 ≤ -(signFold p).2)
    (hle : -(signFold p).2 ≤ weightSum (signFold p).1)
    (hne : sumOf c i (signFold p).1 ≠ (-(signFold p).2).toNat) :
    ∀ cl ∈ guessInts c p, cl.any (evalDlit (gasn c p i)) = true := by
  intro cl hcl
  rw [guessInts, List.mem_append, List.mem_append, List.mem_append] at hcl
  rcases hcl with ((hcl | hcl) | hcl) | hcl
  · -- a subcircuit gate
    rw [subcircuitInts, List.mem_flatMap] at hcl
    obtain ⟨k, hk, hcl⟩ := hcl
    exact gateInts_sat c p i hwf hch (List.mem_range.1 hk) cl hcl
  · -- one of the three always-false units
    have hAcc : falseAcc c = ((c.M : Nat) : Int) := rfl
    have hAdd : falseAddend c = ((c.M + 1 : Nat) : Int) := by
      simp [falseAddend, falseAcc]
    have hCar : falseCarry c = ((c.M + 2 : Nat) : Int) := by
      simp [falseCarry, falseAcc]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl
    · rw [hAcc]
      simpa using falseVar_unit_sat c p i (Or.inl rfl)
    · rw [hAdd]
      simpa using falseVar_unit_sat c p i (Or.inr (Or.inl rfl))
    · rw [hCar]
      simpa using falseVar_unit_sat c p i (Or.inr (Or.inr rfl))
  · -- an adder step
    rw [adderInts, List.mem_flatMap] at hcl
    obtain ⟨t, ht, hcl⟩ := hcl
    rw [List.mem_flatMap] at hcl
    obtain ⟨k, hk, hcl⟩ := hcl
    have ht' : t < (signFold p).1.length := List.mem_range.1 ht
    have hmemx : (signFold p).1.getD t (0, 0) ∈ (signFold p).1 := by
      have heq : (signFold p).1.getD t (0, 0) = (signFold p).1[t] := by
        simp [List.getD, List.getElem?_eq_getElem ht']
      rw [heq]
      exact List.getElem_mem ht'
    obtain ⟨hne0, hlt⟩ := signFold_lits c p hvars _ hmemx
    exact stepInts_sat c p i (List.mem_range.1 hk) rfl hne0 hlt cl hcl
  · -- the disequality clause
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
    subst hcl
    exact neInts_sat c p i h0 hle hne


/-! ### The check, and what it proves -/

/-- Everything the certificate asserts for one GUESS axiom: the subcircuit
    satisfies the AIGER ordering invariant and names only real signals, the
    axiom is linear and cites only the subcircuit's own variables, its target
    is in the range its own weights can reach, and the LRAT proof refutes the
    CNF those determine.

    The last conjunct is `bv_decide`'s own checker, unchanged. -/
def guessOk (c : Aig) (p : Poly) (cert : String) : Bool :=
  c.wf && isLinear p && varsOk c p && childrenOk c &&
    decide (0 ≤ -(signFold p).2) &&
    decide (-(signFold p).2 ≤ weightSum (signFold p).1) &&
    Std.Tactic.BVDecide.Reflect.verifyCert (guessCnf c p) cert


theorem guessCnf_sat (c : Aig) (p : Poly) (i : Nat → Bool) (hwf : c.wf = true)
    (hvars : varsOk c p = true) (hch : childrenOk c = true)
    (h0 : 0 ≤ -(signFold p).2)
    (hle : -(signFold p).2 ≤ weightSum (signFold p).1)
    (hne : sumOf c i (signFold p).1 ≠ (-(signFold p).2).toNat) :
    CNF.eval (gasn c p i) (guessCnf c p) = true := by
  have h := guessInts_sat c p i hwf hvars hch h0 hle hne
  simp only [CNF.eval, guessCnf, List.all_toArray, List.all_eq_true, List.mem_map,
    forall_exists_index, and_imp]
  rintro cl cl' hcl' rfl
  have hc := h cl' hcl'
  simpa [CNF.Clause.eval, List.any_map, Function.comp_def, dlit, evalDlit] using hc

/-- **The GUESS axiom holds.**  For every input to the subcircuit, the axiom's
    polynomial vanishes under the valuation the subcircuit itself induces.

    This is the fact TalisMan's LPAC certificate has been asserting for each
    SAT-guessed identity, now discharged by the refutation CaDiCaL produced for
    it: if the axiom could fail, the assignment read off the subcircuit and the
    adder's own arithmetic would satisfy every clause, contradicting the
    refutation. -/
theorem guess_axiom_vanishes {S : Type} [CommRing S] (c : Aig) (p : Poly)
    (cert : String) (h : guessOk c p cert = true) (i : Nat → Bool) :
    evalPoly (fun v => (β (bval c i v) : S)) p = 0 := by
  simp only [guessOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hwf, hlin⟩, hvars⟩, hch⟩, h0⟩, hle⟩, hcert⟩ := h
  by_contra hzero
  have hbridge := evalPoly_signFold (S := S) c i p hlin hvars
  have hne : sumOf c i (signFold p).1 ≠ (-(signFold p).2).toNat := by
    intro heq
    refine hzero ?_
    rw [hbridge, heq, Int.toNat_of_nonneg h0]
    simp
  have heval := guessCnf_sat c p i hwf hvars hch h0 hle hne
  have hu := Std.Tactic.BVDecide.Reflect.verifyCert_correct _ _ hcert
  rw [hu (gasn c p i)] at heval
  exact Bool.noConfusion heval

/-- The same, packaged for a valuation that is already known to read the
    subcircuit -- the shape `ReflectSound`'s axiom hypothesis wants.  Note the
    valuation is idempotent, since it factors through `β`. -/
theorem guess_axiom_vanishes' {S : Type} [CommRing S] (c : Aig) (p : Poly)
    (cert : String) (h : guessOk c p cert = true) (i : Nat → Bool)
    (σ : Nat → S) (hσ : ∀ v, σ v = β (bval c i v)) :
    evalPoly σ p = 0 ∧ Idem σ := by
  constructor
  · rw [show σ = fun v => (β (bval c i v) : S) from funext hσ]
    exact guess_axiom_vanishes c p cert h i
  · intro v
    rw [hσ]
    cases bval c i v <;> simp [β]


end PacSat
