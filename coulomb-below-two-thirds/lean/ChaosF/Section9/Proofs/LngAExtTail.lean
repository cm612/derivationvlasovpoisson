module


public import ChaosF.Section9.Proofs.LngBExtThree
public import ChaosF.Section9.Proofs.LngBExtFarWindow
public import ChaosF.Section9.Proofs.LngBExtWindow
public import ChaosF.Section9.Proofs.LngAExtPoint

/-! # Absolute row bound outside the long cutoff -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc eb)
open S9 Set MeasureTheory Classical

noncomputable def lngA_ext_tail {N : ℕ} (D : Block N) (i : Fin N) (u : ℝ) : ℝ :=
  (∑ j ∈ Finset.univ.filter (fun j => sc xb N < D.r u i j ∧ D.r u i j ≤ sc eb N), D.F u i j) +
  (∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ sc eb N < D.r u j i), D.F u j i)

lemma lngA_ext_tail_int {N : ℕ} (hN : 2 ≤ N) {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (D : Block N) (hD : Physical D T pad f) (i : Fin N) {s : ℝ} (hs : s ∈ Icc 0 D.tf) :
    IntervalIntegrable (lngA_ext_tail D i) volume 0 s ∧
    (∫ u in (0 : ℝ)..s, lngA_ext_tail D i u) =
      (∫ u in (0 : ℝ)..s, ∑ j ∈ Finset.univ.filter
        (fun j => sc xb N < D.r u i j ∧ D.r u i j ≤ sc eb N), D.F u i j) +
      (∫ u in (0 : ℝ)..s, ∑ j ∈ Finset.univ.filter
        (fun j => j ≠ i ∧ sc eb N < D.r u j i), D.F u j i) := by
  let Q := fun u j => sc xb N < D.r u i j ∧ D.r u i j ≤ sc eb N
  let W := fun u j => j ≠ i ∧ sc eb N < D.r u j i
  let B := fun u => ∑ j ∈ Finset.univ.filter (Q u), D.F u i j
  let C := fun u => ∑ j ∈ Finset.univ.filter (W u), D.F u j i
  have hsub : Icc (0 : ℝ) s ⊆ Icc 0 D.tf := Icc_subset_Icc_right hs.2
  have hint {k : ℝ → ℝ} (hk : IntegrableOn k (Icc 0 D.tf)) :
      IntervalIntegrable k volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr (hk.mono_set hsub)
  have hB : IntervalIntegrable B volume 0 s := by
    refine hint (omi_filter_cont (fun u j => D.F u i j) Q (lngA_phys_F D hD hN i) ?_)
    intro j
    have hm := (lngA_closed_r D hD i j (sc eb N)).measurableSet.diff
      (lngA_closed_r D hD i j (sc xb N)).measurableSet
    convert hm using 1
    ext u
    simp only [Q, mem_inter_iff, mem_ofPred_eq, mem_sdiff, not_and, not_le]
    tauto
  have hC : IntervalIntegrable C volume 0 s := by
    refine hint (omi_filter_cont (fun u j => D.F u j i) W (fun j => lngA_phys_F D hD hN j i) ?_)
    intro j
    by_cases hj : j = i
    · simp [W, hj]
    · have hm := (show MeasurableSet (Icc (0 : ℝ) D.tf) from measurableSet_Icc).diff
        (lngA_closed_r D hD j i (sc eb N)).measurableSet
      convert hm using 1
      ext u
      simp only [W, mem_inter_iff, mem_ofPred_eq, mem_sdiff, not_and, not_le]
      tauto
  exact ⟨hB.add hC, intervalIntegral.integral_add hB hC⟩

lemma lngA_ext_tail_point {N : ℕ} (D : Block N) (i : Fin N) (u : ℝ) :
    (∑ j ∈ Finset.univ.filter (fun j => sc xb N < D.r u i j), D.F u i j) ≤
      lngA_ext_tail D i u := by
  simp only [lngA_ext_tail, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have hF : 0 ≤ D.F u i j := by unfold Block.F Sparse.pairF charge; positivity
  have hsym : D.F u j i = D.F u i j := by
    unfold Block.F Sparse.pairF
    rw [← neg_sub (D.γ u i).1 (D.γ u j).1, xt_coreForce_neg, norm_neg]
  rw [hsym]
  by_cases hb : sc xb N < D.r u i j
  · by_cases he : D.r u i j ≤ sc eb N
    · simp only [hb, he, and_self, ite_true]
      split_ifs <;> linarith
    · have h' : sc eb N < D.r u j i := by
        unfold Block.r at he ⊢
        rw [norm_sub_rev]
        exact lt_of_not_ge he
      have hne : j ≠ i := by
        rintro rfl
        have hz : 0 ≤ sc xb N := Real.rpow_nonneg (Nat.cast_nonneg _) _
        simp [Block.r] at hb
        linarith
      simp [hb,he,hne,h']
  · simp only [hb, false_and, ite_false]
    split_ifs <;> linarith

end ChaosF.Proofs
