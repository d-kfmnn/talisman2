/-
Phase C, C5 -- the multiplier statement.

`spec_vanishesTM` (C4) says the certificate's target polynomial vanishes at
the whole circuit's own valuation. Three things stand between that and a
multiplier statement, mirroring `Spec.lean`'s own R2 bridge -- but the
*shape* of the target is different (finding 2/3 of the Phase C plan): where
AMulet2's own `specPoly` is a Horner-form *product* of two bit-lists
(`polyMul (wpoly aBits) (wpoly bBits)`), TalisMan2's `spec_poly` is a flat
weighted sum of *gate variables* -- `Σ_j out_j·2^j − Σ_(i,j) t_(i,j)·2^(i+j)`
-- because the certificate literally names the partial-product gates, not
the bits multiplied together (`specpoly.cpp`'s `gen_mult_spec_poly`). So
`specPolyTM` has to match that flat shape syntactically (`polyEq` doesn't
factor a sum of gate-variable terms into a product of bit-sums), and the
bridge to `wval(a)·wval(b)` is a genuinely new algebraic argument
(`evalPoly_specPolyTM`), not a reuse of `Spec.lean`'s own `specPoly`
identity -- only the *techniques* downstream of it (`Spec.lean`'s range
argument, `layoutOk`'s width facts) carry over unchanged.
-/
import PacSat.Spec
import PacSat.TalismanAxioms

namespace PacSat

variable {S : Type} [CommRing S]

/-! ### Operand/partial-product variables, in `wval`'s own convention -/

/-- TalisMan2's own operand-bit *variables* (not literals): `c.aBits`/
    `c.bBits` are literal-valued (`layoutOk`'s own convention, reused
    unchanged); this halves each into the variable number `bval`/`βTM`
    read directly. -/
def aVarsTM (c : Aig) : List Nat := (List.range c.aBits.size).map fun k => c.aBits.getD k 0 / 2
def bVarsTM (c : Aig) : List Nat := (List.range c.bBits.size).map fun k => c.bBits.getD k 0 / 2
def outVarsTM (c : Aig) : List Nat := (List.range c.outputs.size).map fun k => c.outputs.getD k 0 / 2

/-- The (i,j) pairs in exactly `gen_mult_spec_poly`'s own flattening order:
    `i` descending `half-1..0` outer, `j` descending `half-1..0` inner
    (`specpoly.hpp`'s own doc comment on `pp_lits_out`). -/
def ppOrder (half : Nat) : List (Nat × Nat) :=
  (List.range half).reverse.flatMap fun i => (List.range half).reverse.map fun j => (i, j)

/-- `ppLayoutOk` and `ppPolyPos` look up slot `k` in an array built once:
    `(ppOrder half).getD k` in the loop over `k` rebuilt and walked the list
    for every slot, 1.5 s each for the 4,096 slots of a 64-bit multiplier. -/
theorem toArray_getD {α : Type} (l : List α) (k : Nat) (d : α) :
    l.toArray.getD k d = l.getD k d := by
  simp only [Array.getD, List.getD, List.size_toArray]
  split <;> simp_all

/-- Every pp slot's own gate really has children `{aBits[i], bBits[j]}` for
    the (i,j) `ppOrder` assigns it -- checked, not assumed, since
    `gen_mult_spec_poly`'s candidate-substitution loop makes the (i,j) ->
    gate map data-dependent, not a fixed formula. -/
def ppLayoutOk (c : Aig) (ppLits : Array Nat) : Bool :=
  let half := c.aBits.size
  let order := (ppOrder half).toArray
  (ppLits.size == half * half) &&
  (List.range ppLits.size).all fun k =>
    let ij := order.getD k (0, 0)
    let l := ppLits.getD k 0
    (c.ninputs < l / 2) && (l / 2 < c.M) &&
      (let ch := c.ands.getD (l / 2 - c.ninputs - 1) (0, 0)
       (ch == (c.aBits.getD ij.1 0, c.bBits.getD ij.2 0)) ||
       (ch == (c.bBits.getD ij.2 0, c.aBits.getD ij.1 0)))

/-- The partial-product half of `specPolyTM`, positive-weighted --
    `specPolyTM` itself negates it via `polyScale`, reusing
    `evalPoly_polyScale` for the sign rather than baking `-2^(i+j)` into
    each term (the two are `polyEq`-equivalent -- `Int` multiplication
    computes the same coefficient either way -- but the factored form
    keeps `evalPoly_specPolyTM`'s own proof working with positive weights
    throughout). -/
def ppPolyPos (c : Aig) (ppLits : Array Nat) : Poly :=
  let half := c.aBits.size
  let order := (ppOrder half).toArray
  (List.range ppLits.size).map fun k =>
    let ij := order.getD k (0, 0)
    ((2 : Int) ^ (ij.1 + ij.2), [ppLits.getD k 0 / 2])

theorem ppPolyPos_eq (c : Aig) (ppLits : Array Nat) :
    ppPolyPos c ppLits = (List.range ppLits.size).map fun k =>
      let ij := (ppOrder c.aBits.size).getD k (0, 0)
      ((2 : Int) ^ (ij.1 + ij.2), [ppLits.getD k 0 / 2]) := by
  simp only [ppPolyPos, toArray_getD]

/-- TalisMan2's own specification polynomial: `Σ_j out_j·2^j −
    Σ_(i,j) t_(i,j)·2^(i+j)`, a weighted sum of *gate variables* -- matches
    `spec_poly`'s literal shape (`CoeffVec coeff(i)` for outputs,
    `CoeffVec coeff(i+j,-1)` for partial products, confirmed from
    `coeff_vec.hpp`'s constructor), unlike `Spec.lean`'s `specPoly`. -/
def specPolyTM (c : Aig) (ppLits : Array Nat) : Poly :=
  wpoly (outVarsTM c) ++ polyScale (-1) (ppPolyPos c ppLits)

def checkSpecTMP (c : Aig) (gax : Array (Option Nat)) (grec : Array (Option GuessRecordTM))
    (ppLits : Array Nat) (pc : Cert) (n : Nat) : Bool :=
  checkAllTMP c gax grec pc n && layoutOk c && ppLayoutOk c ppLits &&
    polyEq pc.target (specPolyTM c ppLits)

/-- Parses the certificate once for its three uses, 0.55 s each at 64 bits
    (as `checkSpec` for AMulet). -/
def checkSpecTM (c : Aig) (gax : Array (Option Nat)) (grec : Array (Option GuessRecordTM))
    (ppLits : Array Nat) (cert : String) (n : Nat) : Bool :=
  checkSpecTMP c gax grec ppLits (parseCert cert) n

theorem checkSpecTM_eq (c : Aig) (gax : Array (Option Nat))
    (grec : Array (Option GuessRecordTM)) (ppLits : Array Nat) (cert : String) (n : Nat) :
    checkSpecTM c gax grec ppLits cert n = (checkAllTM c gax grec cert n && layoutOk c &&
      ppLayoutOk c ppLits && polyEq (certTarget cert) (specPolyTM c ppLits)) := rfl

/-! ### `evalPoly_specPolyTM`'s supporting machinery

Ties the flat, gate-variable-indexed `specPolyTM` to the Horner-product
identity `Spec.lean`'s own `specPoly` gets for free from `polyMul`. The
route: (1) a per-slot term-value congruence, using `ppLayoutOk`'s gate
identity to swap each degree-1 `[ppLits[k]/2]` monomial for the degree-2
`[aVars[i],bVars[j]]` one it's semantically equal to under `βTM`, without
changing slot order; (2) a list-permutation argument moving `ppOrder`'s
descending enumeration to the ascending one that (3) matches `polyMul`'s
own raw (pre-`normalize`) fold structure literally, letting
`evalPoly_polyMul`/`evalPoly_wpoly` finish it. -/

private theorem flatMap_perm_congr {α β} (l : List α) (f g : α → List β)
    (h : ∀ x ∈ l, (f x).Perm (g x)) : (l.flatMap f).Perm (l.flatMap g) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    exact List.Perm.append (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

/-- The ascending (i,j) enumeration `polyMul`'s own raw fold matches. -/
private def ascendingOrder (half : Nat) : List (Nat × Nat) :=
  (List.range half).flatMap fun i => (List.range half).map fun j => (i, j)

private theorem ppOrder_perm_ascending (half : Nat) :
    (ppOrder half).Perm (ascendingOrder half) := by
  unfold ppOrder ascendingOrder
  refine (List.Perm.flatMap_right _ (List.reverse_perm _)).trans ?_
  apply flatMap_perm_congr
  intro i _
  exact List.Perm.map _ (List.reverse_perm _)

private theorem wpoly_append (as bs : List Nat) :
    wpoly (as ++ bs) = wpoly as ++ polyScale ((2 : Int) ^ as.length) (wpoly bs) := by
  induction as with
  | nil => simp [wpoly, polyScale]
  | cons a as ih =>
    simp only [List.cons_append, wpoly, List.length_cons, ih, polyScale, List.map_append,
      List.map_map, List.cons_append]
    have hfun : ((fun t : Int × Mono => (2 * t.1, t.2)) ∘
                  fun t : Int × Mono => (2 ^ as.length * t.1, t.2))
        = (fun t : Int × Mono => (2 ^ (as.length + 1) * t.1, t.2)) := by
      funext t
      simp only [Function.comp_apply]
      congr 1
      ring
    rw [hfun]

/-- `wpoly`'s list, given via an index function directly rather than
    `wpoly`'s own head-recursion -- lets later steps work with
    `List.range`'s structure instead of `wpoly`'s. -/
private theorem wpoly_eq_range_map (f : Nat → Nat) (n : Nat) :
    wpoly ((List.range n).map f) = (List.range n).map fun i => ((2 : Int) ^ i, [f i]) := by
  induction n with
  | zero => simp [wpoly]
  | succ n ih =>
    rw [List.range_succ, List.map_append, wpoly_append, ih, List.map_append]
    simp only [List.length_map, List.length_range, List.map_cons, List.map_nil, wpoly,
      polyScale, mul_one]

private def rawMul (a b : Poly) : Poly :=
  a.foldr (fun t acc => b.map (fun u => (t.1 * u.1, monMul t.2 u.2)) ++ acc) []

/-- `rawMul`'s raw fold, expressed via the ascending-order enumeration --
    the shape `evalPoly_perm` connects `ppOrder`'s enumeration to. -/
private theorem rawMul_eq_flatMap (is bList : List Nat) (fa fb : Nat → Nat) :
    rawMul (is.map fun i => ((2 : Int) ^ i, [fa i])) (bList.map fun j => ((2 : Int) ^ j, [fb j]))
      = (is.flatMap fun i => bList.map fun j => (i, j)).map fun ij =>
          ((2 : Int) ^ (ij.1 + ij.2), monMul [fa ij.1] [fb ij.2]) := by
  induction is with
  | nil => simp [rawMul]
  | cons i is ih =>
    simp only [List.map_cons, rawMul, List.foldr_cons, List.flatMap_cons, List.map_append]
    rw [show (List.foldr (fun t acc => List.map (fun u => (t.1 * u.1, monMul t.2 u.2))
              (List.map (fun j => ((2 : Int) ^ j, [fb j])) bList) ++ acc) []
              (List.map (fun i => ((2 : Int) ^ i, [fa i])) is))
          = rawMul (is.map fun i => ((2 : Int) ^ i, [fa i])) (bList.map fun j => ((2:Int)^j, [fb j]))
          from rfl,
       ih]
    congr 1
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply]
    congr 1
    ring

/-- If two functions agree in *evalPoly-value* (not necessarily as terms)
    at every element of `l`, mapping `l` through either gives the same
    `evalPoly` -- what lets a degree-1 term (`ppLits[k]/2`) be swapped for
    a degree-2 one (`[a_i,b_j]`) it's semantically equal to under `βTM`,
    without touching slot order. -/
private theorem evalPoly_list_congr {S} [CommRing S] {σ : Nat → S} {α} (l : List α)
    (f g : α → Int × Mono)
    (h : ∀ x ∈ l, (f x).1 * evalMono σ (f x).2 = (g x).1 * evalMono σ (g x).2) :
    evalPoly σ (l.map f) = evalPoly σ (l.map g) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, evalPoly_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

/-- A list of index/value pairs, read off by `range`+`getD`, reconstructs
    the list itself -- lets a slot-indexed construction be related to
    `ppOrder`'s own list structure directly. -/
private theorem range_map_getD_eq_self (l : List (Nat × Nat)) :
    (List.range l.length).map (fun k => l.getD k (0, 0)) = l := by
  induction l with
  | nil => simp
  | cons x xs _ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1

/-- One pp slot's own gate value equals the product of the two operand-bit
    values it's checked against -- the semantic fact `ppLayoutOk`'s check
    exists to certify. -/
private theorem pp_slot_gate_identity (c : Aig) (hc : c.wf = true) (i : Nat → Bool)
    {ai bi l : Nat} (hl0 : c.ninputs < l / 2) (hlM : l / 2 < c.M)
    (hch : c.ands.getD (l / 2 - c.ninputs - 1) (0, 0) = (ai, bi) ∨
           c.ands.getD (l / 2 - c.ninputs - 1) (0, 0) = (bi, ai)) :
    bval c i (l / 2) = (c.denote i ai && c.denote i bi) := by
  have hk : l / 2 - c.ninputs - 1 < c.ands.size := by rw [Aig.M] at hlM; omega
  have hd : c.ands.getD (l / 2 - c.ninputs - 1) (0, 0) = c.ands[l / 2 - c.ninputs - 1] := by
    simp [Array.getD, hk]
  rw [hd] at hch
  obtain ⟨h0, h1⟩ := Aig.wf_and c hc _ hk
  have hden : c.denote i (2 * (l / 2)) =
      (c.denote i (c.ands[l / 2 - c.ninputs - 1]).1 && c.denote i (c.ands[l / 2 - c.ninputs - 1]).2) := by
    rw [show 2 * (l / 2) = 2 * (c.ninputs + 1 + (l / 2 - c.ninputs - 1)) by omega]
    exact Aig.denote_and c i _ hk h0 h1
  show c.denote i (2 * (l / 2)) = _
  rw [hden]
  rcases hch with hch | hch
  · rw [hch]
  · rw [hch]; simp [Bool.and_comm]

private theorem ppOrder_length (half : Nat) : (ppOrder half).length = half * half := by
  simp [ppOrder, List.length_flatMap]

/-- `layoutOk`'s merge-sort check pins `aBits ++ bBits` to a permutation of
    the even literals `2, 4, .., 2*ninputs` -- so every entry, in particular
    the one any `getD` reads (its out-of-range default `0` is even too), is
    itself even. Needed for `bval`'s `2*(l/2)=l` roundtrip on `aBits`/`bBits`
    entries in `evalPoly_specPolyTM`'s gate-identity step. -/
private theorem layoutOk_aBits_even (c : Aig) (hlay : layoutOk c = true) (k : Nat) :
    c.aBits.getD k 0 % 2 = 0 := by
  simp only [layoutOk, Bool.and_eq_true, beq_iff_eq] at hlay
  have hperm : (c.aBits.toList ++ c.bBits.toList).Perm ((List.range c.ninputs).map (fun k => 2 * (k + 1))) := by
    rw [← hlay.2]; exact (List.mergeSort_perm _ _).symm
  by_cases hk : k < c.aBits.size
  · have hmem : c.aBits.getD k 0 ∈ c.aBits.toList ++ c.bBits.toList := by
      apply List.mem_append_left
      have heq : c.aBits.getD k 0 = c.aBits.toList.getD k 0 := by
        simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList]
      rw [heq, ← List.getElem_eq_getD 0 (h := by rwa [← Array.size_eq_length_toList])]
      exact List.getElem_mem _
    obtain ⟨j, -, hj⟩ := List.mem_map.1 (hperm.mem_iff.1 hmem)
    omega
  · simp [Array.getD, hk]

private theorem layoutOk_bBits_even (c : Aig) (hlay : layoutOk c = true) (k : Nat) :
    c.bBits.getD k 0 % 2 = 0 := by
  simp only [layoutOk, Bool.and_eq_true, beq_iff_eq] at hlay
  have hperm : (c.aBits.toList ++ c.bBits.toList).Perm ((List.range c.ninputs).map (fun k => 2 * (k + 1))) := by
    rw [← hlay.2]; exact (List.mergeSort_perm _ _).symm
  by_cases hk : k < c.bBits.size
  · have hmem : c.bBits.getD k 0 ∈ c.aBits.toList ++ c.bBits.toList := by
      apply List.mem_append_right
      have heq : c.bBits.getD k 0 = c.bBits.toList.getD k 0 := by
        simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList]
      rw [heq, ← List.getElem_eq_getD 0 (h := by rwa [← Array.size_eq_length_toList])]
      exact List.getElem_mem _
    obtain ⟨j, -, hj⟩ := List.mem_map.1 (hperm.mem_iff.1 hmem)
    omega
  · simp [Array.getD, hk]

/-- **The algebraic heart of Phase C5.** `specPolyTM`'s value is the real
    bit product, given `ppLayoutOk`'s check -- `evalPoly_specPolyTM` re-
    derives `Spec.lean`'s own Horner-product identity, routed through gate
    variables rather than a literal bit-product term (see the file header). -/
theorem evalPoly_specPolyTM {S} [CommRing S] (c : Aig) (hc : c.wf = true) (hlay : layoutOk c = true)
    (i : Nat → Bool) (ppLits : Array Nat) (hpp : ppLayoutOk c ppLits = true) :
    evalPoly (βTM (S := S) c i) (specPolyTM c ppLits)
      = wval (βTM c i) (outVarsTM c) - wval (βTM c i) (aVarsTM c) * wval (βTM c i) (bVarsTM c) := by
  set σ := βTM (S := S) c i with hσ
  set half := c.aBits.size with hhalf
  have hab : c.aBits.size = c.bBits.size := by
    simp only [layoutOk, Bool.and_eq_true, beq_iff_eq] at hlay
    exact hlay.1.1.1
  simp only [ppLayoutOk, toArray_getD, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hpp
  obtain ⟨hsize, hcheck⟩ := hpp
  rw [specPolyTM, evalPoly_append, evalPoly_wpoly, evalPoly_polyScale]
  rw [show ((-1 : Int) : S) * evalPoly σ (ppPolyPos c ppLits) = -evalPoly σ (ppPolyPos c ppLits) by ring,
      sub_eq_add_neg]
  congr 1
  -- Goal: evalPoly σ (ppPolyPos c ppLits) = wval σ (aVarsTM c) * wval σ (bVarsTM c)
  rw [ppPolyPos_eq]
  set fa : Nat → Nat := fun k => c.aBits.getD k 0 / 2 with hfa
  set fb : Nat → Nat := fun k => c.bBits.getD k 0 / 2 with hfb
  set g : Nat × Nat → Int × Mono :=
    fun ij => ((2 : Int) ^ (ij.1 + ij.2), monMul [fa ij.1] [fb ij.2]) with hg
  -- Step A: swap each degree-1 `[ppLits[k]/2]` term for the degree-2
  -- `[aBits[i]/2, bBits[j]/2]` one it's semantically equal to under σ.
  have stepA : evalPoly σ ((List.range ppLits.size).map fun k : Nat =>
        let ij := (ppOrder half).getD k (0, 0);
        ((2 : Int) ^ (ij.1 + ij.2), [ppLits.getD k 0 / 2]))
      = evalPoly σ ((List.range ppLits.size).map fun k : Nat => g ((ppOrder half).getD k (0, 0))) := by
    apply evalPoly_list_congr
    intro k hk
    have hk' := hcheck k hk
    simp only [decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hk'
    obtain ⟨⟨hl0, hlM⟩, hch⟩ := hk'
    have hgate := pp_slot_gate_identity c hc i hl0 hlM hch
    dsimp only [hg]
    rw [evalMono_monMul (idem_βTM c i)]
    congr 1
    have hae := layoutOk_aBits_even c hlay ((ppOrder c.aBits.size).getD k (0, 0)).1
    have hbe := layoutOk_bBits_even c hlay ((ppOrder c.aBits.size).getD k (0, 0)).2
    simp only [evalMono_cons, evalMono_nil, mul_one]
    show σ (ppLits.getD k 0 / 2) = σ _ * σ _
    rw [hσ, βTM, βTM, βTM, hgate, beta_and]
    congr 2
    · rw [bval, show 2 * (c.aBits.getD ((ppOrder c.aBits.size).getD k (0, 0)).1 0 / 2)
            = c.aBits.getD ((ppOrder c.aBits.size).getD k (0, 0)).1 0 by omega]
    · rw [bval, show 2 * (c.bBits.getD ((ppOrder c.aBits.size).getD k (0, 0)).2 0 / 2)
            = c.bBits.getD ((ppOrder c.aBits.size).getD k (0, 0)).2 0 by omega]
  rw [stepA]
  -- Step A': re-index by `ppOrder half` directly (its own length, matching
  -- `ppLayoutOk`'s size check), not via `ppLits.size`+lookup.
  have stepA' : (List.range ppLits.size).map (fun k : Nat => g ((ppOrder half).getD k (0, 0)))
      = (ppOrder half).map g := by
    have hlen : ppLits.size = (ppOrder half).length := by rw [ppOrder_length, ← hsize]
    rw [hlen]
    show (List.range (ppOrder half).length).map ((fun ij => g ij) ∘ fun k => (ppOrder half).getD k (0,0)) = _
    rw [← List.map_map, range_map_getD_eq_self]
  rw [stepA']
  -- Step B: reorder to the ascending enumeration `polyMul`'s own raw fold matches.
  rw [evalPoly_perm (List.Perm.map g (ppOrder_perm_ascending half))]
  -- Step C: match `polyMul`'s own raw fold structure and finish.
  have stepC : (ascendingOrder half).map g
      = rawMul (wpoly (aVarsTM c)) (wpoly (bVarsTM c)) := by
    rw [ascendingOrder, ← rawMul_eq_flatMap (List.range half) (List.range half) fa fb,
        ← wpoly_eq_range_map fa half, ← wpoly_eq_range_map fb half]
    simp only [aVarsTM, bVarsTM, hfa, hfb, hhalf, ← hab]
  rw [stepC, rawMul, evalPoly_products (idem_βTM c i), evalPoly_wpoly, evalPoly_wpoly]

/-! ### The multiplier statement

Follows `Spec.lean`'s own `is_multiplier_alg`/`is_multiplier_bv` closely (the
range argument, `layoutOk`'s width facts, `ZMod.natCast_eq_natCast_iff`) --
reusing the *technique*, not the statement, since `evalPoly_specPolyTM`
supplies a different identity than `Spec.lean`'s own `evalPoly_specPoly`. -/

theorem wval_βTM (c : Aig) (i : Nat → Bool) (l : List Nat) :
    wval (βTM (S := S) c i) l = ((bitsVal (bval c i) l : Nat) : S) := by
  induction l with
  | nil => simp [wval, bitsVal]
  | cons x xs ih =>
    rw [wval, ih, bitsVal, βTM, beta_natCast]
    push_cast
    ring

def outValTM (c : Aig) (i : Nat → Bool) : Nat := bitsVal (bval c i) (outVarsTM c)
def aValTM (c : Aig) (i : Nat → Bool) : Nat := bitsVal (bval c i) (aVarsTM c)
def bValTM (c : Aig) (i : Nat → Bool) : Nat := bitsVal (bval c i) (bVarsTM c)

theorem is_multiplierTM (c : Aig) (gax : Array (Option Nat)) (grec : Array (Option GuessRecordTM))
    (ppLits : Array Nat) (cert : String) (n : Nat)
    (hchk : checkSpecTM c gax grec ppLits cert n = true) (i : Nat → Bool) :
    outValTM c i = aValTM c i * bValTM c i := by
  rw [checkSpecTM_eq, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨hall, hlay⟩, hpp⟩, hpe⟩ := hchk
  have hlay' := hlay
  simp only [layoutOk, Bool.and_eq_true, beq_iff_eq] at hlay'
  obtain ⟨⟨hab, hn2⟩, hout⟩ := hlay'.1
  have hnn : c.ninputs = n := by
    have hall' := hall
    rw [checkAllTM_eq, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hall'
    simpa using hall'.1.1.1
  have hcwf : c.wf = true := by
    have hall' := hall
    rw [checkAllTM_eq, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hall'
    exact hall'.1.1.2
  have hvan : evalPoly (βTM (S := ZMod (2 ^ n)) c i) (certTarget cert) = 0 :=
    spec_vanishesTM c i gax grec cert n (two_pow_eq_zero n) hall
  rw [polyEq_sound (idem_βTM c i) hpe, evalPoly_specPolyTM c hcwf hlay i ppLits hpp,
      wval_βTM, wval_βTM, wval_βTM] at hvan
  have hcast : ((aValTM c i * bValTM c i : Nat) : ZMod (2 ^ n)) = ((outValTM c i : Nat) : ZMod (2 ^ n)) := by
    rw [outValTM, aValTM, bValTM]
    push_cast
    linear_combination -hvan
  have hlenO : (outVarsTM c).length = n := by simp [outVarsTM, hout, hnn]
  have hO : outValTM c i < 2 ^ n := by rw [outValTM, ← hlenO]; exact bitsVal_lt _ _
  have hAB : aValTM c i * bValTM c i < 2 ^ n := by
    have hA := bitsVal_lt (bval c i) (aVarsTM c)
    have hB := bitsVal_lt (bval c i) (bVarsTM c)
    have hsum : (aVarsTM c).length + (bVarsTM c).length = n := by
      simp only [aVarsTM, bVarsTM, List.length_map, List.length_range]; omega
    calc aValTM c i * bValTM c i
        < 2 ^ (aVarsTM c).length * 2 ^ (bVarsTM c).length := Nat.mul_lt_mul'' hA hB
      _ = 2 ^ n := by rw [← pow_add, hsum]
  have hmod : aValTM c i * bValTM c i ≡ outValTM c i [MOD 2 ^ n] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).1 hcast
  exact (hmod.eq_of_lt_of_lt hAB hO).symm

/-- **TalisMan2's circuit multiplies**, as bit vectors. -/
theorem is_multiplier_bvTM (c : Aig) (gax : Array (Option Nat)) (grec : Array (Option GuessRecordTM))
    (ppLits : Array Nat) (cert : String) (n : Nat)
    (hchk : checkSpecTM c gax grec ppLits cert n = true) (i : Nat → Bool) :
    (BitVec.ofBoolListLE ((outVarsTM c).map (bval c i))).toNat
      = (BitVec.ofBoolListLE ((aVarsTM c).map (bval c i))).toNat
        * (BitVec.ofBoolListLE ((bVarsTM c).map (bval c i))).toNat := by
  rw [toNat_ofBoolListLE_map, toNat_ofBoolListLE_map, toNat_ofBoolListLE_map]
  exact is_multiplierTM c gax grec ppLits cert n hchk i

end PacSat
