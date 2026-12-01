/-
Phase D -- closing TalisMan2's own transcription gap, the counterpart to
`Aiger.lean`'s `fromFile` for AMulet2 (the paper's `sec:transcribe`).

TalisMan's certificate is about `circuitTM`, a circuit built by parsing a
numeric string TalisMan's own C++ emitter wrote from its internal model.
Nothing checks that string is a faithful transcription of the actual input
`.aig` file, and AMulet2's way out -- define the circuit as `fromFile` of the
file's bytes and drop the transcription -- is not available:
`talisman/src/gate.cpp`'s `allocate_gates`/`set_parents_and_children` make
`circuitTM.ands` the file's own AND section *followed by* `MM` synthetic
"output-buffer" gates (`ch0 := slit(j)`, the file's own raw output literal;
`ch1 := 1`, `Gate`'s default) and up to `(NN/2)^2` synthetic partial-product
gates, neither of which the file contains (753 vs. 673 AND entries on
`sp-ar-cl-8.aig`, e.g.).

So the file is parsed with `fromFile`, exactly as for AMulet2, and compared:
`fileMatchesTM` checks that `circuitTM.ands`'s *prefix* agrees with the
file's AND section, that each output-buffer gate's child is the file's own
output literal, and that both name the same operand bits. The final theorem
is then *the same statement* AMulet2's files end in -- about the circuit
`fromFile` builds, read through `outIdx`/`Aig.sig` -- so a reader compares
one statement, not two.

The two tools store `Aig.outputs` differently: AMulet2 (and `fromFile`) as
raw AIGER *literals*, TalisMan as the even literals of its buffer gates, which
`outVarsTM` halves into variables for `bval`. Applying TalisMan's
`outVarsTM`/`bval` to the file side would silently misread every negated
output (`sp-ar-cl-8.aig`: 15 of 16 output literals are odd). That never
happens here: `outVarsTM`/`aVarsTM`/`bVarsTM`/`bval` are only ever applied to
`circuitTM`, and the file side is only ever read through `Aig.sig`/`denote`,
which handle negation by construction.
-/
import PacSat.Aiger
import PacSat.TalismanSpec

namespace PacSat

/-! ### Comparing the whole circuit against the file -/

/-- TalisMan's circuit `c` against the circuit `o` the file describes
    (`fromFile`): `c`'s `.ands` begins with `o`'s, each output `j` of `c` is
    a buffer gate whose child is `o`'s output literal `j`, and the two have
    the same inputs and operand layout. -/
def fileMatchesTM (c o : Aig) : Bool :=
  (c.ninputs == o.ninputs) &&
  (o.outputs.size == c.outputs.size) &&
  (c.aBits == o.aBits) && (c.bBits == o.bBits) &&
  (o.ands.size + o.outputs.size ≤ c.ands.size) &&
  ((List.range o.ands.size).all fun k =>
     c.ands.getD k (0, 0) == o.ands.getD k (0, 0)) &&
  ((List.range o.outputs.size).all fun j =>
     (c.outputs.getD j 0 == 2 * (c.ninputs + 1 + (o.ands.size + j))) &&
     (c.ands.getD (o.ands.size + j) (0, 0) == (o.outputs.getD j 0, 1)) &&
     decide (o.outputs.getD j 0 < 2 * (o.ninputs + 1 + o.ands.size)))

theorem fileMatchesTM_spec {c o : Aig} (h : fileMatchesTM c o = true) :
    c.ninputs = o.ninputs ∧ o.outputs.size = c.outputs.size ∧
    c.aBits = o.aBits ∧ c.bBits = o.bBits ∧
    o.ands.size + o.outputs.size ≤ c.ands.size ∧
    (∀ k, k < o.ands.size → c.ands.getD k (0, 0) = o.ands.getD k (0, 0)) ∧
    (∀ j, j < o.outputs.size →
      c.outputs.getD j 0 = 2 * (c.ninputs + 1 + (o.ands.size + j)) ∧
      c.ands.getD (o.ands.size + j) (0, 0) = (o.outputs.getD j 0, 1) ∧
      o.outputs.getD j 0 < 2 * (o.ninputs + 1 + o.ands.size)) := by
  simp only [fileMatchesTM, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, fun j hj => ⟨(h7 j hj).1.1, (h7 j hj).1.2, (h7 j hj).2⟩⟩

/-! ### Denotation depends only on a verified prefix -/

/-- If `c` is well-formed and `fc`'s `.ands` agrees with `c`'s on the first
    `k` entries, then denoting any literal within that prefix's own range
    gives the same answer on either circuit. `fc` need not itself be
    well-formed: its recursion is bounded *because* it agrees with `c`'s
    already-bounded prefix, not independently -- proved by strong induction
    on the literal, `Aig.denote`'s own termination measure. -/
theorem denote_prefix_agree (c fc : Aig) (hcwf : c.wf = true)
    (hni : c.ninputs = fc.ninputs) (k : Nat) (hkc : k ≤ c.ands.size) (hkfc : k ≤ fc.ands.size)
    (hpre : ∀ j, j < k → c.ands.getD j (0, 0) = fc.ands.getD j (0, 0))
    (i : Nat → Bool) : ∀ l, l < 2 * (c.ninputs + 1 + k) → c.denote i l = fc.denote i l := by
  intro l
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro hl
    rcases Nat.eq_zero_or_pos l with rfl | hpos
    · simp [Aig.denote_zero]
    by_cases hodd : l % 2 = 1
    · rw [Aig.denote_odd c i hodd, Aig.denote_odd fc i hodd]
      have : l - 1 < 2 * (c.ninputs + 1 + k) := by omega
      rw [ih (l - 1) (by omega) this]
    · have heven : l % 2 = 0 := by omega
      by_cases hle : l ≤ 2 * c.ninputs
      · rw [Aig.denote_input c i heven (by omega) hle,
            Aig.denote_input fc i heven (by omega) (by omega)]
      · have hgt : 2 * c.ninputs < l := by omega
        set idx := l / 2 - c.ninputs - 1 with hidx
        have hidxk : idx < k := by omega
        have hidxc : idx < c.ands.size := by omega
        have hidxfc : idx < fc.ands.size := by omega
        have heq := hpre idx hidxk
        have hcget : c.ands.getD idx (0, 0) = c.ands[idx] := by
          simp [Array.getD, hidxc]
        have hfcget : fc.ands.getD idx (0, 0) = fc.ands[idx] := by
          simp [Array.getD, hidxfc]
        rw [hcget, hfcget] at heq
        obtain ⟨h0, h1⟩ := Aig.wf_and c hcwf idx hidxc
        have hb0 : (c.ands[idx]).1 < l := by omega
        have hb1 : (c.ands[idx]).2 < l := by omega
        have hcd : c.denote i l = (c.denote i (c.ands[idx]).1 && c.denote i (c.ands[idx]).2) := by
          have : l = 2 * (c.ninputs + 1 + idx) := by omega
          rw [this]; exact Aig.denote_and c i idx hidxc h0 h1
        have hfcd : fc.denote i l = (fc.denote i (c.ands[idx]).1 && fc.denote i (c.ands[idx]).2) := by
          have hlfc : l = 2 * (fc.ninputs + 1 + idx) := by omega
          have h0fc : (fc.ands[idx]).1 < 2 * (fc.ninputs + 1 + idx) := by rw [← heq, ← hlfc]; exact hb0
          have h1fc : (fc.ands[idx]).2 < 2 * (fc.ninputs + 1 + idx) := by rw [← heq, ← hlfc]; exact hb1
          rw [hlfc, Aig.denote_and fc i idx hidxfc h0fc h1fc, heq]
        rw [hcd, hfcd, ih (c.ands[idx]).1 hb0 (by omega), ih (c.ands[idx]).2 hb1 (by omega)]

/-! ### Operand bits are input literals -/

/-- `layoutOk`'s merge-sort check pins `aBits ++ bBits` to a permutation of
    the input literals `2, 4, .., 2*ninputs`. -/
theorem layoutOk_mem {c : Aig} (hlay : layoutOk c = true) {x : Nat}
    (hx : x ∈ c.aBits.toList ++ c.bBits.toList) : x % 2 = 0 ∧ x ≤ 2 * c.ninputs := by
  simp only [layoutOk, Bool.and_eq_true, beq_iff_eq] at hlay
  have hperm : (c.aBits.toList ++ c.bBits.toList).Perm
      ((List.range c.ninputs).map (fun k => 2 * (k + 1))) := by
    rw [← hlay.2]; exact (List.mergeSort_perm _ _).symm
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (hperm.mem_iff.1 hx)
  simp only [List.mem_range] at hj
  omega

theorem aVarsTM_eq (c : Aig) : aVarsTM c = c.aBits.toList.map (· / 2) := by
  apply List.ext_getElem
  · simp [aVarsTM]
  · intro k h1 h2
    simp [aVarsTM, Array.getD, show k < c.aBits.size by simpa [aVarsTM] using h1]

theorem bVarsTM_eq (c : Aig) : bVarsTM c = c.bBits.toList.map (· / 2) := by
  apply List.ext_getElem
  · simp [bVarsTM]
  · intro k h1 h2
    simp [bVarsTM, Array.getD, show k < c.bBits.size by simpa [bVarsTM] using h1]

/-! ### The read theorem -/

/-- **The circuit the file's own bytes describe multiplies.** The statement is
    AMulet2's (`is_multiplier_bv`), about `o`; with `o := fromFile ...` it is
    about the input file. `is_multiplier_bvTM` says the same of `c`, and
    `fileMatchesTM` moves it across: below the file's last AND gate the two
    circuits agree (`denote_prefix_agree`), the operand bits are inputs, and
    each of `c`'s outputs buffers the file's output literal. -/
theorem is_multiplier_gp
    (c : Aig) (gax : Array (Option Nat)) (grec : Array (Option GuessRecordTM))
    (ppLits : Array Nat) (cert : String) (n : Nat)
    (hchk : checkSpecTM c gax grec ppLits cert n = true)
    (o : Aig) (hmatch : fileMatchesTM c o = true) (i : Nat → Bool) :
    (BitVec.ofBoolListLE ((outIdx o).map (o.sig i))).toNat
      = (BitVec.ofBoolListLE (o.aBits.toList.map (o.sig i))).toNat
        * (BitVec.ofBoolListLE (o.bBits.toList.map (o.sig i))).toNat := by
  obtain ⟨hni, hnout, hA, hB, hsize, hpre, hout⟩ := fileMatchesTM_spec hmatch
  have hchk' := hchk
  rw [checkSpecTM_eq, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hchk'
  have hlay : layoutOk c = true := hchk'.1.1.2
  have hcwf : c.wf = true := by
    have hall := hchk'.1.1.1
    rw [checkAllTM_eq, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hall
    exact hall.1.1.2
  -- Below the file's last AND gate, TalisMan's circuit and the file's agree.
  have hagree : ∀ l, l < 2 * (c.ninputs + 1 + o.ands.size) → c.denote i l = o.denote i l :=
    denote_prefix_agree c o hcwf hni o.ands.size (by omega) le_rfl hpre i
  -- Operands: every operand bit is an input literal.
  have hop : ∀ x, x ∈ c.aBits.toList ++ c.bBits.toList → bval c i (x / 2) = o.sig i x := by
    intro x hx
    obtain ⟨hev, hle⟩ := layoutOk_mem hlay hx
    have h2 : 2 * (x / 2) = x := by omega
    rw [bval, h2, Aig.sig_of_lt o i (by simp only [Aig.M]; omega)]
    exact hagree x (by omega)
  have hopA : (aVarsTM c).map (bval c i) = o.aBits.toList.map (o.sig i) := by
    rw [aVarsTM_eq, List.map_map, ← hA]
    apply List.map_congr_left
    intro x hx
    exact hop x (List.mem_append_left _ hx)
  have hopB : (bVarsTM c).map (bval c i) = o.bBits.toList.map (o.sig i) := by
    rw [bVarsTM_eq, List.map_map, ← hB]
    apply List.map_congr_left
    intro x hx
    exact hop x (List.mem_append_right _ hx)
  -- Outputs: TalisMan's output `j` buffers the file's output literal `j`.
  have hstep : ∀ j, j < o.outputs.size →
      bval c i (c.outputs.getD j 0 / 2) = o.denote i (o.outputs.getD j 0) := by
    intro j hj
    obtain ⟨hout1, hout2, hout3⟩ := hout j hj
    have hidx : o.ands.size + j < c.ands.size := by omega
    obtain ⟨h0, h1⟩ := Aig.wf_and c hcwf (o.ands.size + j) hidx
    have hget : c.ands.getD (o.ands.size + j) (0, 0) = c.ands[o.ands.size + j] := by
      simp [Array.getD, hidx]
    rw [hget] at hout2
    rw [bval, hout1, show 2 * (c.ninputs + 1 + (o.ands.size + j)) / 2
          = c.ninputs + 1 + (o.ands.size + j) by omega,
        Aig.denote_and c i (o.ands.size + j) hidx h0 h1, hout2]
    simp only [Aig.denote_one, Bool.and_true]
    exact hagree _ (by omega)
  have hlist : (outVarsTM c).map (bval c i) = (outIdx o).map (o.sig i) := by
    simp only [outVarsTM, outIdx, List.map_map, hnout]
    apply List.map_congr_left
    intro j hj
    simp only [Function.comp_apply, Aig.sig_out]
    exact hstep j (by rw [hnout]; exact List.mem_range.1 hj)
  rw [← hlist, ← hopA, ← hopB]
  exact is_multiplier_bvTM c gax grec ppLits cert n hchk i

end PacSat
