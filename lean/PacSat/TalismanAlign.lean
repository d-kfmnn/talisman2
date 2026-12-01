/-
Phase C, C4-align -- the subcircuit <-> whole-circuit bridge.

`TalismanGuess.lean`'s `guess_axiom_vanishes` proves a GUESS axiom's
polynomial vanishes under its own *subcircuit's* semantics, for every
assignment to the subcircuit's own (locally-numbered) variables. To make
that a fact about the *whole circuit*, something has to say "this
subcircuit really computes what those global gates compute" -- a bridge
Phase B never needed, since B1-B3 stop at the subcircuit-local fact.

`Sat.lean`'s `alignOk`/`align_denote` already have the right *shape* of
machinery (AMulet's own adder-substitution feature needs exactly this kind
of "one AIG reproduces nodes of another" argument), but not the right
*shape of map*: `Sat.lean`'s two AIGs share primary-input numbering
directly (`a.ninputs = b.ninputs`, inputs identity-map), which holds for a
before/after-substitution pair but not for a subcircuit extraction, whose
local inputs are a smaller, arbitrarily renumbered cut through the whole
circuit -- `certify_sat.cpp`'s `number_subcircuit` gives every local
variable (input *or* AND-node) a fresh, small local id with no relation to
its global one beyond the explicit map.

That map (`localToGlobal`) covers *every* local variable, not just AND
nodes -- unlike `Sat.lean`'s rewritten circuit, whose new AND-nodes can
legitimately have no counterpart, a subcircuit's own inputs and AND-nodes
always have one (they're all real global gates). So `alignVarTM` below is
total, not `Option`, and there is nothing to *check* about how inputs map:
the bridge theorem instantiates the subcircuit's semantics at a valuation
*derived from* the whole circuit's real inputs through this very map, so
agreement at the leaves holds by construction, not by a side condition.
Only the AND-node structure needs checking (`alignOkTM`).
-/
import PacSat.TalismanEncode

namespace PacSat

variable {S : Type} [CommRing S]

/-! ### The alignment -/

/-- Read the emitter's numeric form of the local-to-global map --
`certify_sat.cpp`'s `SubcircuitNumbering.global_of[1..]`, one whole-circuit
variable number per subcircuit-local variable number, both 1-indexed (entry
`k` of the array is local variable `k+1`'s global counterpart). -/
def parseLocalToGlobalWith (tok : String → List Int) (s : String) : Array Nat :=
  match tok s with
  | n :: ts => (parseNats n.toNat ts #[]).1
  | [] => #[]

def parseLocalToGlobal (s : String) : Array Nat := parseLocalToGlobalWith tokenize s

/-- The whole-circuit variable that subcircuit variable `v` denotes. Total:
    every subcircuit-local variable, input or AND-node, has a real global
    counterpart (see the file header) -- unlike `Sat.lean`'s `alignVar`,
    whose rewritten circuit can have genuinely unaligned new AND-nodes. -/
def alignVarTM (localToGlobal : Array Nat) (v : Nat) : Nat :=
  if v = 0 then 0 else localToGlobal.getD (v - 1) 0

/-- The same, on literals: the polarity rides along. -/
def alignLitTM (localToGlobal : Array Nat) (l : Nat) : Nat :=
  2 * alignVarTM localToGlobal (l / 2) + l % 2

/-- An aligned AND node really has the aligned definition of the node it
    claims to reproduce -- checked, not assumed, exactly `alignOk`'s own
    discipline. Nothing to check about how inputs align (see the file
    header): only that every subcircuit AND-node's mapped counterpart is
    itself a whole-circuit AND-node with matching (unordered) children. -/
def alignOkTM (whole sub : Aig) (localToGlobal : Array Nat) : Bool :=
  (localToGlobal.size == sub.M - 1) &&
  (List.range sub.ands.size).all fun k =>
    let w := alignVarTM localToGlobal (sub.ninputs + 1 + k)
    (whole.ninputs < w) && (w < whole.M) &&
      (let p := whole.ands.getD (w - whole.ninputs - 1) (0, 0)
       let m0 := alignLitTM localToGlobal (sub.ands.getD k (0, 0)).1
       let m1 := alignLitTM localToGlobal (sub.ands.getD k (0, 0)).2
       (p == (m0, m1)) || (p == (m1, m0)))

theorem alignOkTM_size {whole sub : Aig} {localToGlobal : Array Nat}
    (h : alignOkTM whole sub localToGlobal = true) :
    localToGlobal.size = sub.M - 1 := by
  simp only [alignOkTM, Bool.and_eq_true, beq_iff_eq] at h; exact h.1

/-- What `alignOkTM` says about one subcircuit AND-node, unpacked. -/
theorem alignOkTM_and {whole sub : Aig} {localToGlobal : Array Nat}
    (hok : alignOkTM whole sub localToGlobal = true) {k : Nat} (hk : k < sub.ands.size) :
    whole.ninputs < alignVarTM localToGlobal (sub.ninputs + 1 + k) ∧
    alignVarTM localToGlobal (sub.ninputs + 1 + k) < whole.M ∧
    (whole.ands.getD (alignVarTM localToGlobal (sub.ninputs + 1 + k) - whole.ninputs - 1) (0, 0)
        = (alignLitTM localToGlobal (sub.ands.getD k (0, 0)).1,
           alignLitTM localToGlobal (sub.ands.getD k (0, 0)).2) ∨
     whole.ands.getD (alignVarTM localToGlobal (sub.ninputs + 1 + k) - whole.ninputs - 1) (0, 0)
        = (alignLitTM localToGlobal (sub.ands.getD k (0, 0)).2,
           alignLitTM localToGlobal (sub.ands.getD k (0, 0)).1)) := by
  simp only [alignOkTM, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  have h := hok.2 k (List.mem_range.2 hk)
  simp only [decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- **An aligned subcircuit computes what it reproduces.** The valuation fed
    to `sub.denote` is not an independent one, but derived from the whole
    circuit's real input `i` through the very map being checked -- reading
    `sub`'s boundary exactly where `whole` denotes the corresponding global
    variable, so the leaves agree by construction and only the AND-node
    recursion needs `alignOkTM`. -/
theorem align_denoteTM (whole sub : Aig) (localToGlobal : Array Nat)
    (hwhole : whole.wf = true) (hsub : sub.wf = true)
    (hok : alignOkTM whole sub localToGlobal = true) (i : Nat → Bool) :
    ∀ v, v < sub.M →
      sub.denote (fun x => whole.denote i (2 * alignVarTM localToGlobal (x / 2))) (2 * v)
        = whole.denote i (2 * alignVarTM localToGlobal v) := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro hvM
    by_cases hin : v ≤ sub.ninputs
    · rcases Nat.eq_zero_or_pos v with rfl | hpos
      · simp [alignVarTM, Aig.denote_zero]
      · rw [Aig.denote_input sub _ (by omega) (by omega) (by omega)]
        show whole.denote i (2 * alignVarTM localToGlobal ((2 * v) / 2))
               = whole.denote i (2 * alignVarTM localToGlobal v)
        rw [show (2 * v) / 2 = v by omega]
    · -- an AND node: unfold both definitions and match them fanin by fanin
      set k := v - sub.ninputs - 1 with hk
      have hks : k < sub.ands.size := by rw [Aig.M] at hvM; omega
      have hvk : v = sub.ninputs + 1 + k := by omega
      have hbd : sub.ands.getD k (0, 0) = sub.ands[k] := by simp [Array.getD, hks]
      obtain ⟨hb0, hb1⟩ := Aig.wf_and sub hsub k hks
      have hbden : sub.denote (fun x => whole.denote i (2 * alignVarTM localToGlobal (x / 2))) (2 * v)
          = (sub.denote (fun x => whole.denote i (2 * alignVarTM localToGlobal (x / 2)))
               (sub.ands.getD k (0, 0)).1 &&
             sub.denote (fun x => whole.denote i (2 * alignVarTM localToGlobal (x / 2)))
               (sub.ands.getD k (0, 0)).2) := by
        rw [hbd, hvk]; exact Aig.denote_and sub _ k hks hb0 hb1
      have fan : ∀ l, l < 2 * v →
          sub.denote (fun x => whole.denote i (2 * alignVarTM localToGlobal (x / 2))) l
            = whole.denote i (alignLitTM localToGlobal l) := by
        intro l hlt
        rw [Aig.denote_split sub _ l, Aig.denote_split whole i (alignLitTM localToGlobal l)]
        have heq : l / 2 < sub.M := by omega
        have hpar := ih (l / 2) (by omega) heq
        have hlp : l % 2 = alignLitTM localToGlobal l % 2 := by
          simp only [alignLitTM]; omega
        have hld : 2 * ((alignLitTM localToGlobal l) / 2) = 2 * alignVarTM localToGlobal (l / 2) := by
          simp only [alignLitTM]; omega
        rw [hpar, hlp, hld]
      have e0 := fan (sub.ands.getD k (0, 0)).1 (by rw [hbd]; omega)
      have e1 := fan (sub.ands.getD k (0, 0)).2 (by rw [hbd]; omega)
      -- alignOkTM_and's facts are stated at `sub.ninputs + 1 + k`; convert
      -- to `v` (via `hvk`) *before* abbreviating `alignVarTM localToGlobal v`
      -- as `w`, so `set` actually catches every occurrence.
      obtain ⟨hwlo, hwhi, hp⟩ := alignOkTM_and hok hks
      rw [← hvk] at hwlo hwhi hp
      set w := alignVarTM localToGlobal v with hw
      have hkas : w - whole.ninputs - 1 < whole.ands.size := by rw [Aig.M] at hwhi; omega
      have had : whole.ands.getD (w - whole.ninputs - 1) (0, 0) = whole.ands[w - whole.ninputs - 1] := by
        simp [Array.getD, hkas]
      obtain ⟨ha0, ha1⟩ := Aig.wf_and whole hwhole _ hkas
      have haden : whole.denote i (2 * w)
          = (whole.denote i (whole.ands.getD (w - whole.ninputs - 1) (0, 0)).1 &&
             whole.denote i (whole.ands.getD (w - whole.ninputs - 1) (0, 0)).2) := by
        rw [had, show 2 * w = 2 * (whole.ninputs + 1 + (w - whole.ninputs - 1)) by omega]
        exact Aig.denote_and whole i _ hkas ha0 ha1
      rw [hbden, haden, e0, e1]
      rcases hp with hp | hp <;> rw [hp] <;> simp [Bool.and_comm]

/-! ### Relabeling a polynomial through the map -/

/-- Relabel a polynomial's variables through `localToGlobal` -- the pure
    syntactic operation connecting a GUESS axiom's local polynomial (what
    `guessOk` checks) to the global one the whole-circuit certificate
    actually cites at that axiom's index. -/
def relabelPoly (localToGlobal : Array Nat) (p : Poly) : Poly :=
  p.map fun t => (t.1, t.2.map (alignVarTM localToGlobal))

theorem evalMono_relabelMono (σ : Nat → S) (localToGlobal : Array Nat) (m : Mono) :
    evalMono σ (m.map (alignVarTM localToGlobal))
      = evalMono (fun v => σ (alignVarTM localToGlobal v)) m := by
  simp only [evalMono, List.map_map]
  rfl

theorem evalPoly_relabelPoly (σ : Nat → S) (localToGlobal : Array Nat) (p : Poly) :
    evalPoly σ (relabelPoly localToGlobal p)
      = evalPoly (fun v => σ (alignVarTM localToGlobal v)) p := by
  induction p with
  | nil => simp [relabelPoly, evalPoly]
  | cons t ts ih =>
    obtain ⟨c, m⟩ := t
    simp only [relabelPoly, List.map_cons, evalPoly_cons'] at *
    rw [ih, evalMono_relabelMono]

/-! ### One certified GUESS axiom, related to the whole circuit -/

/-- One certified GUESS axiom's data: the subcircuit it was established
    over, its own local axiom polynomial, the local-to-global map, and its
    LRAT refutation -- straight from `CertifiedGuessProof`
    (`lpac.cpp`'s `LpacGuessRecord`, C2), so the Lean emitter (C6) turns
    this into a structure literal with no re-parsing of the manifest's
    human-readable comment lines. -/
structure GuessRecordTM where
  idx           : Nat
  sub           : Aig
  localPoly     : Poly
  localToGlobal : Array Nat
  lrat          : String

/-- Everything one certified GUESS axiom's record must satisfy to back a
    citation of `p` at whole-circuit index `idx`: it really is this
    record, its own local check passes, the polynomial the whole-circuit
    certificate cites at `idx` really is this record's local polynomial
    relabeled through its own map, and the subcircuit really computes what
    those global gates compute. -/
def guessRecordOkTM (whole : Aig) (r : GuessRecordTM) (idx : Nat) (p : Poly) : Bool :=
  (r.idx == idx) && guessOk r.sub r.localPoly r.lrat &&
    polyEq p (relabelPoly r.localToGlobal r.localPoly) &&
    alignOkTM whole r.sub r.localToGlobal

/-! ### Transporting `evalPoly` across the alignment

`align_denoteTM` only relates the two valuations at variables `< sub.M`;
`varsOk` is exactly the fact that a checked GUESS polynomial cites none
outside that range. Composing them needs a congruence restricted to the
variables a `Poly` actually mentions, not full function equality -- proved
directly by induction, mirroring `varsOk`'s own `List.all`/`List.all`
nesting one layer at a time (`evalMono_alignVarTM_eq` for a `Mono`,
`evalPoly_alignVarTM_eq` for a `Poly`). -/

theorem evalMono_alignVarTM_eq {S} [CommRing S] (whole sub : Aig) (localToGlobal : Array Nat)
    (hwhole : whole.wf = true) (hsub : sub.wf = true)
    (hok : alignOkTM whole sub localToGlobal = true) (i : Nat → Bool) (m : Mono)
    (hvars : m.all (fun v => 0 < v && v < sub.M) = true) :
    evalMono (fun v => βTM (S := S) whole i (alignVarTM localToGlobal v)) m
      = evalMono (fun v =>
          (β (bval sub (fun x => whole.denote i (2 * alignVarTM localToGlobal (x / 2))) v) : S)) m := by
  induction m with
  | nil => simp [evalMono]
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hvars
    simp only [evalMono_cons]
    rw [ih hvars.2]
    congr 1
    have hxM := hvars.1.2
    have := align_denoteTM whole sub localToGlobal hwhole hsub hok i x hxM
    simp only [βTM, bval] at *
    rw [this]

theorem evalPoly_alignVarTM_eq {S} [CommRing S] (whole sub : Aig) (localToGlobal : Array Nat)
    (hwhole : whole.wf = true) (hsub : sub.wf = true)
    (hok : alignOkTM whole sub localToGlobal = true) (i : Nat → Bool) (p : Poly)
    (hvars : varsOk sub p = true) :
    evalPoly (fun v => βTM (S := S) whole i (alignVarTM localToGlobal v)) p
      = evalPoly (fun v =>
          (β (bval sub (fun x => whole.denote i (2 * alignVarTM localToGlobal (x / 2))) v) : S)) p := by
  induction p with
  | nil => simp [evalPoly]
  | cons t ts ih =>
    obtain ⟨c, m⟩ := t
    simp only [varsOk, List.all_cons, Bool.and_eq_true] at hvars
    simp only [evalPoly_cons']
    rw [evalMono_alignVarTM_eq whole sub localToGlobal hwhole hsub hok i m hvars.1,
        ih hvars.2]

/-- **A certified GUESS axiom's polynomial vanishes under the whole
    circuit's own semantics.** Composes `guess_axiom_vanishes` (Phase B,
    unchanged) with `align_denoteTM`: instantiate the subcircuit-local fact
    at the one valuation that reads the whole circuit's real denotation
    back through the alignment, so the leaves already agree and only the
    AND-node structure needed checking. -/
theorem guessRecordOkTM_vanish {S} [CommRing S] (whole : Aig) (hwhole : whole.wf = true)
    (r : GuessRecordTM) (idx : Nat) (p : Poly) (i : Nat → Bool)
    (h : guessRecordOkTM whole r idx p = true) :
    evalPoly (βTM (S := S) whole i) p = 0 := by
  simp only [guessRecordOkTM, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨-, hgok⟩, hpe⟩, halign⟩ := h
  have hgok' := hgok
  simp only [guessOk, Bool.and_eq_true] at hgok'
  -- `&&` is left-associative, so `guessOk`'s seven conjuncts land as
  -- `((((((wf ∧ isLinear) ∧ varsOk) ∧ childrenOk) ∧ decide1) ∧ decide2) ∧ verifyCert)`.
  have hsubwf : r.sub.wf = true := hgok'.1.1.1.1.1.1
  have hvo : varsOk r.sub r.localPoly = true := hgok'.1.1.1.1.2
  set i' : Nat → Bool := fun x => whole.denote i (2 * alignVarTM r.localToGlobal (x / 2)) with hi'
  have hvan := guess_axiom_vanishes (S := S) r.sub r.localPoly r.lrat hgok i'
  rw [polyEq_sound (idem_βTM whole i) hpe, evalPoly_relabelPoly,
      evalPoly_alignVarTM_eq whole r.sub r.localToGlobal hwhole hsubwf halign i r.localPoly hvo,
      ← hi', hvan]

end PacSat
