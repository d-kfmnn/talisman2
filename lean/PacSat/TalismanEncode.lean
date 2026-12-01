/-
Phase C, C3 -- the whole-circuit gate axioms, TalisMan2's own Lemma 1.

`Encode.lean` derives AMulet2's own axiom set purely from its `Aig`: one
modulus axiom, one `andPoly` per AND node, one `outPoly` per output (since
AMulet's outputs are literals with no gate of their own). TalisMan2's
situation is simpler in one respect and different in the numbering
convention in another:

  * **One uniform gate-polynomial function, not two.**
    `Polynomial::get_gate_poly(g) = g - c0*c1` (`polynomial.cpp:401-421`) has
    no special case for output-buffer or partial-product gates -- every one
    of TalisMan's own `s_j`/`t_{i,j}` nodes is an ordinary `Gate` with real
    `(ch0,ch1)` children (`ch1=1` for the single-child output case), so
    every one of them is just another `ands` entry once the whole gate array
    is serialized (`lean.cpp`'s `talisman_lean_aig_string`). No separate
    `outPolyTM`.
  * **Different variable-numbering convention.** `lpac.cpp`'s `write_poly`
    indexes Poly monomial variables by AIGER *variable number*
    (`g->get_var() >> 1`), not by *literal* the way `Encode.lean`'s
    `litPoly` does. `TalismanGuess.lean`'s `bval c i v := c.denote i (2*v)`
    is already exactly this convention (built for the same reason, one
    level down at the subcircuit scale) -- reused here verbatim, which also
    means `litPolyTM`/`andPolyTM` need no `l < 2*c.M` range hypothesis the
    way `Encode.lean`'s versions do: `bval` is total over every variable
    number, just as `Aig.denote` is total over every literal.
-/
import PacSat.Aig
import PacSat.ReflectSound
import PacSat.Spec
import PacSat.TalismanGuess

namespace PacSat

variable {S : Type} [CommRing S]

/-! ### The encoding -/

/-- The polynomial of an AIGER literal, indexed by *variable number*
    (`l / 2`) rather than literal -- `TalismanGuess.lean`'s `slit`'s own
    convention, restated as a `Poly` rather than a signed-literal encoding.
    Compare `Encode.lean`'s `litPoly`, which indexes by literal `l`. -/
def litPolyTM (l : Nat) : Poly :=
  if l = 0 then []
  else if l = 1 then [(1, [])]
  else if l % 2 = 1 then [(1, []), (-1, [l / 2])]
  else [(1, [l / 2])]

/-- The gate constraint of `ands`-entry `k`: `x_{ninputs+1+k} - p(rhs0) *
    p(rhs1)`, `x_{ninputs+1+k}`'s own *variable number* being the node's own
    definitional index (no doubling, unlike `Encode.lean`'s `andPoly`).
    Uniform over AND gates, output-buffer gates (`rhs1 = 1`) and
    partial-product gates alike -- see the file header. Sign convention is
    `polynomial.cpp`'s own `get_gate_poly`'s (`g - c0*c1`, positive lhs) --
    the *opposite* of `Encode.lean`'s `andPoly` (`-lhs + product`), found by
    diffing against a real emitted certificate (a literal-for-literal port
    of `andPoly`'s sign silently passed every self-referential hand-built
    test, since `evalPoly_andPolyTM`'s own `=0` conclusion is sign-blind --
    only `polyEq` against real data catches it). -/
def andPolyTM (c : Aig) (k : Nat) : Poly :=
  (1, [c.ninputs + 1 + k]) ::
    polyScale (-1) (polyMul (litPolyTM (c.ands.getD k (0, 0)).1) (litPolyTM (c.ands.getD k (0, 0)).2))

/-! ### The valuation induced by the circuit -/

/-- The valuation TalisMan's certificate is checked against: variable number
    `v` reads whole-circuit node `2*v` -- `TalismanGuess.lean`'s `bval`,
    reused verbatim (it is already exactly this convention, one level down
    at the subcircuit scale). -/
def βTM (c : Aig) (i : Nat → Bool) : Nat → S := fun v => β (bval c i v)

theorem idem_βTM (c : Aig) (i : Nat → Bool) : Idem (βTM (S := S) c i) := by
  intro v
  cases h : bval c i v <;> simp [βTM, h, β]

/-! ### Each derived axiom vanishes -/

theorem evalPoly_litPolyTM (c : Aig) (i : Nat → Bool) (l : Nat) :
    evalPoly (βTM (S := S) c i) (litPolyTM l) = β (c.denote i l) := by
  rcases Nat.eq_zero_or_pos l with rfl | hpos
  · simp [litPolyTM, evalPoly]
  by_cases h1 : l = 1
  · subst h1; simp [litPolyTM, evalPoly, evalMono]
  by_cases hodd : l % 2 = 1
  · rw [Aig.denote_odd c i hodd, beta_not]
    simp only [litPolyTM, if_neg (by omega : ¬ l = 0), if_neg h1, if_pos hodd]
    rw [evalPoly_cons', evalPoly_cons', evalPoly_nil]
    have heq : (2 * (l / 2) : Nat) = l - 1 := by omega
    simp only [evalMono_cons, evalMono_nil, mul_one, βTM, bval, heq]
    push_cast
    ring
  · simp only [litPolyTM, if_neg (by omega : ¬ l = 0), if_neg h1, if_neg hodd]
    rw [evalPoly_cons', evalPoly_nil]
    have heq : (2 * (l / 2) : Nat) = l := by omega
    simp [evalMono, βTM, bval, heq]

theorem evalPoly_modulusTM (c : Aig) (i : Nat → Bool) (hmod : (2 : S) ^ c.ninputs = 0) :
    evalPoly (βTM (S := S) c i) [((2 : Int) ^ c.ninputs, ([] : Mono))] = 0 := by
  rw [evalPoly_cons', evalPoly_nil]
  push_cast
  simp [evalMono, hmod]

theorem evalPoly_andPolyTM (c : Aig) (hc : c.wf = true) (i : Nat → Bool)
    {k : Nat} (hk : k < c.ands.size) :
    evalPoly (βTM (S := S) c i) (andPolyTM c k) = 0 := by
  obtain ⟨h0, h1⟩ := c.wf_and hc k hk
  have hget : c.ands.getD k (0, 0) = c.ands[k] := by
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk]
  rw [andPolyTM, hget, evalPoly_cons', evalPoly_polyScale, evalPoly_polyMul (idem_βTM c i),
      evalPoly_litPolyTM c i (c.ands[k]).1, evalPoly_litPolyTM c i (c.ands[k]).2]
  simp only [evalMono_cons, evalMono_nil, mul_one, βTM, bval]
  rw [c.denote_and i k hk h0 h1, beta_and]
  push_cast
  ring

/-- The axioms the whole circuit derives: the modulus, then one `andPolyTM`
    per `ands` entry, in array order -- no separate output clause (see the
    file header). -/
def deriveAxiomsTM (c : Aig) : List (Nat × Poly) :=
  (1, [((2 : Int) ^ c.ninputs, ([] : Mono))]) ::
    (List.range c.ands.size).map fun k => (k + 2, andPolyTM c k)

/-- **TalisMan's own Lemma 1.** Every polynomial the whole circuit gives
    rise to vanishes at the valuation the circuit itself induces. -/
theorem deriveAxiomsTM_vanish (c : Aig) (hc : c.wf = true) (i : Nat → Bool)
    (hmod : (2 : S) ^ c.ninputs = 0) :
    ∀ n p, (n, p) ∈ deriveAxiomsTM c → evalPoly (βTM (S := S) c i) p = 0 := by
  intro n p hp
  simp only [deriveAxiomsTM, List.mem_cons, List.mem_map, List.mem_range,
             Prod.mk.injEq] at hp
  rcases hp with ⟨-, rfl⟩ | ⟨k, hk, -, rfl⟩
  · exact evalPoly_modulusTM c i hmod
  · exact evalPoly_andPolyTM c hc i hk

end PacSat
