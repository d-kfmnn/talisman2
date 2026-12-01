/-
Phase C, C4 -- per-axiom classification (`axiomsOkTM`/`checkAllTM`).

`Encode.lean`'s `polysMatch` is a single positional list-walk because every
one of AMulet2's own axioms is uniformly re-derivable from the AIG, in a
fixed emission order matching the certificate's own. TalisMan2's axiom set
does not have that uniformity: `lpac_axiom_for_gate` assigns each gate
axiom's index *lazily, in citation order* (memoized in `gate_axiom_idx`),
not as a fixed function of array position -- so `deriveAxiomsTM c` (every
node, in array order) and the certificate's own axiom list are neither the
same length nor aligned by position, even before GUESS axioms (verified
against their own subcircuit data, not re-derivable from the whole AIG at
all) enter the mix. Each certificate axiom needs classifying and checking
on its own terms.

That classification comes from `lpac.cpp`'s own bookkeeping (C2), not from
inspecting a polynomial's shape: `gax`/`grec` are sparse arrays, indexed by
axiom index, built straight from `lpac_gate_axiom_table()`/
`lpac_guess_records()` -- O(1) lookup per axiom, avoiding the `List.find?`
O(n^2) trap FINDINGS.md section 9 already measured. Multi-level
decomposition axioms have no entry in either array and so fall through to
`false` -- the certificate-level enforcement (`lpac_all_axioms_lean_checkable`,
C2) is a *precondition* the whole-circuit emitter (C6) checks before ever
writing a `.lean` file, but `axiomsOkTM` itself never trusts that: an
axiom this file can't classify makes the whole check fail, not silently
succeed.
-/
import PacSat.TalismanGrecParse

namespace PacSat

variable {S : Type} [CommRing S]

/-- Everything one certificate axiom must satisfy to be citable: the
    modulus (idx 1, checked against its own known content), an ordinary
    single-level gate identity (`gax`'s entry names the gate's own
    variable; checked in range and matched against `andPolyTM` at that
    AND-node's own position), or a certified GUESS axiom (`grec`'s entry).
    Anything else -- above all a multi-level decomposition axiom, which has
    no entry in either array -- makes this `false`. -/
def axiomOkTM (c : Aig) (gax : Array (Option Nat)) (grec : Array (Option GuessRecordTM))
    (idx : Nat) (p : Poly) : Bool :=
  if idx = 1 then
    polyEq p [((2 : Int) ^ c.ninputs, ([] : Mono))]
  else match gax.getD (idx - 1) none with
  | some gv =>
    (c.ninputs < gv) && (gv < c.M) && polyEq p (andPolyTM c (gv - c.ninputs - 1))
  | none => match grec.getD (idx - 1) none with
    | some r => guessRecordOkTM c r idx p
    | none => false

/-- Every certificate axiom, classified and checked. -/
def axiomsOkTM (c : Aig) (gax : Array (Option Nat)) (grec : Array (Option GuessRecordTM))
    (axs : List (Nat × Poly)) : Bool :=
  axs.all fun t => axiomOkTM c gax grec t.1 t.2

theorem axiomOkTM_sound (c : Aig) (hc : c.wf = true) (i : Nat → Bool)
    (hmod : (2 : S) ^ c.ninputs = 0) (gax : Array (Option Nat))
    (grec : Array (Option GuessRecordTM)) (idx : Nat) (p : Poly)
    (h : axiomOkTM c gax grec idx p = true) :
    evalPoly (βTM (S := S) c i) p = 0 := by
  simp only [axiomOkTM] at h
  split at h
  · rename_i hidx
    rw [polyEq_sound (idem_βTM c i) h]
    exact evalPoly_modulusTM c i hmod
  · rename_i hidx
    split at h
    · rename_i gv hgv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hgv0, hgvM⟩, hpe⟩ := h
      rw [Aig.M] at hgvM
      rw [polyEq_sound (idem_βTM c i) hpe]
      exact evalPoly_andPolyTM c hc i (by omega)
    · rename_i hgv
      split at h
      · rename_i r hr
        exact guessRecordOkTM_vanish c hc r idx p i h
      · exact absurd h (by simp)

theorem axiomsOkTM_sound (c : Aig) (hc : c.wf = true) (i : Nat → Bool)
    (hmod : (2 : S) ^ c.ninputs = 0) (gax : Array (Option Nat))
    (grec : Array (Option GuessRecordTM)) (axs : List (Nat × Poly))
    (hok : axiomsOkTM c gax grec axs = true) :
    ∀ idx p, (idx, p) ∈ axs → evalPoly (βTM (S := S) c i) p = 0 := by
  intro idx p hp
  simp only [axiomsOkTM, List.all_eq_true] at hok
  exact axiomOkTM_sound c hc i hmod gax grec idx p (hok (idx, p) hp)

/-- Everything TalisMan2's own reflective backend checks, in one Boolean:
    the input count (pins the coefficient ring), well-formedness, that
    every certificate axiom classifies and checks, and the replay itself. -/
def checkAllTMP (c : Aig) (gax : Array (Option Nat)) (grec : Array (Option GuessRecordTM))
    (pc : Cert) (n : Nat) : Bool :=
  (c.ninputs == n) && c.wf && axiomsOkTM c gax grec pc.axioms && checkParsed pc

def checkAllTM (c : Aig) (gax : Array (Option Nat)) (grec : Array (Option GuessRecordTM))
    (cert : String) (n : Nat) : Bool :=
  checkAllTMP c gax grec (parseCert cert) n

theorem checkAllTM_eq (c : Aig) (gax : Array (Option Nat))
    (grec : Array (Option GuessRecordTM)) (cert : String) (n : Nat) :
    checkAllTM c gax grec cert n = ((c.ninputs == n) && c.wf &&
      axiomsOkTM c gax grec (certAxioms cert) && checkCert cert) := rfl

/-- **TalisMan2's own reflective-backend theorem.** One decidable check on
    data and one fact about the coefficient ring, and the certificate's
    target polynomial vanishes at the valuation the whole circuit induces. -/
theorem spec_vanishesTM (c : Aig) (i : Nat → Bool) (gax : Array (Option Nat))
    (grec : Array (Option GuessRecordTM)) (cert : String) (n : Nat)
    (hmod : (2 : S) ^ n = 0) (hall : checkAllTM c gax grec cert n = true) :
    evalPoly (βTM (S := S) c i) (certTarget cert) = 0 := by
  rw [checkAllTM_eq] at hall
  simp only [Bool.and_eq_true, beq_iff_eq] at hall
  obtain ⟨⟨⟨hn, hwf⟩, hax⟩, hchk⟩ := hall
  refine checkCert_sound (idem_βTM c i) cert ?_ hchk
  exact axiomsOkTM_sound c hwf i (by rw [hn]; exact hmod) gax grec _ hax

end PacSat
