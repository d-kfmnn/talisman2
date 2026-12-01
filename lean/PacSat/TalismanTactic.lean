/-
The `talisman` tactic -- `Tactic.lean` for the Guess-and-Prove instantiation.

Same shape as `amulet`, and for the same reason: the generated file should
state its claim once, not expose the chain of intermediates that reaches it.
The claim is also the same: a TalisMan file ends in the statement an AMulet
file ends in, about the circuit `fromFile` reads from the input's bytes.
Separate module so that the AMulet tactic does not depend on the TalisMan
development.

The width is pinned as it is there: `checkAllTM` requires `c.ninputs == n`, so
`c.ninputs` is the only `n` at which the check can hold, and the wrapper fixes
it rather than making the caller repeat it.
-/
import Lean
import PacSat.TalismanAiger

namespace PacSat

/-- The whole of what a TalisMan run has to check, as one Boolean: the
    certificate against TalisMan's circuit `c` and its guessed lemmas, and
    `c` against the circuit `o` the AIGER file describes. -/
def checkFileTM (c : Aig) (gax : Array (Option Nat))
    (grec : Array (Option GuessRecordTM)) (ppLits : Array Nat)
    (cert : String) (o : Aig) : Bool :=
  checkSpecTM c gax grec ppLits cert c.ninputs && fileMatchesTM c o

theorem is_multiplier_bv_of_fileTM (c : Aig) (gax : Array (Option Nat))
    (grec : Array (Option GuessRecordTM)) (ppLits : Array Nat)
    (cert : String) (o : Aig)
    (h : checkFileTM c gax grec ppLits cert o = true) (i : Nat → Bool) :
    (BitVec.ofBoolListLE ((outIdx o).map (o.sig i))).toNat
      = (BitVec.ofBoolListLE (o.aBits.toList.map (o.sig i))).toNat
        * (BitVec.ofBoolListLE (o.bBits.toList.map (o.sig i))).toNat := by
  rw [checkFileTM, Bool.and_eq_true] at h
  exact is_multiplier_gp c gax grec ppLits cert c.ninputs h.1 o h.2 i

/-- `talisman c gax grec ppLits cert` proves that the circuit in the goal --
    `fromFile` of the input's bytes, in a generated file -- multiplies, in one
    `native_decide`. `c` is TalisMan's own copy of the circuit, which the
    certificate is about.

    Five `ident`s rather than `term`s, for the reason `amulet … transfer` takes
    them: adjacent `term`s cannot be parsed apart. -/
syntax (name := talismanTac)
  "talisman " ident ident ident ident ident : tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| talisman $c:ident $gax:ident $grec:ident $ppLits:ident $cert:ident) => do
    evalTactic (← `(tactic| intros))
    evalTactic (← `(tactic|
      refine PacSat.is_multiplier_bv_of_fileTM $c $gax $grec $ppLits $cert _ ?hchk _))
    evalTactic (← `(tactic| all_goals native_decide))

end PacSat
