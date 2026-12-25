module

public import ChaosF.Section9.Proofs.LngBStops
public import ChaosF.Section9.Proofs.LngALocal
public import ChaosF.Section2.Proofs.ExtKernel

/-! # Part F, Section 9: decomposition of the exterior impulse (L10168–10204) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc eb)
open S9 Set MeasureTheory Classical

theorem lngB_ext_three {N : ℕ} (hN : 2 ≤ N) {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (D : Block N) (hD : Physical D T pad f) (H : Entries N) (hh : IsHistory D H)
    (i : Fin N) {s : ℝ} (hs : s ∈ Icc 0 D.tf) (he : s ≤ entry D H i) :
    (∫ u in (0 : ℝ)..s, ∑ j ∈ Finset.univ.filter (fun j => j ∉ grp D i), D.F u i j) ≤
      sc xD N + (∫ u in (0 : ℝ)..s, ∑ j ∈ Finset.univ.filter
        (fun j => sc xb N < D.r u i j ∧ D.r u i j ≤ sc eb N), D.F u i j) +
      (∫ u in (0 : ℝ)..s, ∑ j ∈ Finset.univ.filter
        (fun j => j ≠ i ∧ sc eb N < D.r u j i), D.F u j i) := by
  let G := fun u => ∑ j ∈ Finset.univ.filter (fun j => j ∉ grp D i), D.F u i j
  let P := fun u j => j ∉ grp D i ∧ D.r u i j ≤ sc xb N
  let Q := fun u j => sc xb N < D.r u i j ∧ D.r u i j ≤ sc eb N
  let W := fun u j => j ≠ i ∧ sc eb N < D.r u j i
  let A := fun u => ∑ j ∈ Finset.univ.filter (P u), D.F u i j
  let B := fun u => ∑ j ∈ Finset.univ.filter (Q u), D.F u i j
  let C := fun u => ∑ j ∈ Finset.univ.filter (W u), D.F u j i
  have hsub : Icc (0 : ℝ) s ⊆ Icc 0 D.tf := Icc_subset_Icc_right hs.2
  have hint {k : ℝ → ℝ} (hk : IntegrableOn k (Icc 0 D.tf)) :
      IntervalIntegrable k volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr (hk.mono_set hsub)
  have hG : IntervalIntegrable G volume 0 s :=
    hint ((continuousOn_finsetSum _ fun j _ => lngA_phys_F D hD hN i j).integrableOn_Icc)
  have hA : IntervalIntegrable A volume 0 s := by
    refine hint (omi_filter_cont (fun u j => D.F u i j) P (lngA_phys_F D hD hN i) ?_)
    intro j
    by_cases hj : j ∈ grp D i
    · simp [P, hj]
    · simpa only [P, hj, not_false_eq_true, true_and] using
        (lngA_closed_r D hD i j (sc xb N)).measurableSet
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
  have hcmp (u : ℝ) : G u ≤ A u + B u + C u := by
    simp only [G, A, B, C, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hF : 0 ≤ D.F u i j := by
      unfold Block.F Sparse.pairF charge
      positivity
    have hsym : D.F u j i = D.F u i j := by
      unfold Block.F Sparse.pairF
      rw [← neg_sub (D.γ u i).1 (D.γ u j).1, xt_coreForce_neg, norm_neg]
    rw [hsym]
    by_cases hj : j ∈ grp D i
    · simp [hj]
      split_ifs <;> linarith
    · have hne : j ≠ i := fun e => hj (e.symm ▸ lngA_grp_self D i)
      by_cases hb : D.r u i j ≤ sc xb N
      · simp [P, Q, hj, hb, not_lt.mpr hb]
        split_ifs <;> linarith
      · have hb' := lt_of_not_ge hb
        by_cases he' : D.r u i j ≤ sc eb N
        · simp [P, Q, hj, hb, hb', he']
          split_ifs <;> linarith
        · have hw : W u j := ⟨hne, by simpa only [Block.r, norm_sub_rev (D.γ u j).1] using lt_of_not_ge he'⟩
          simp [P, Q, hj, hb, he', hw]
  have ht := lngB_imp_le D hD hN H hh hs i he
  rw [imp, min_eq_left he] at ht
  change (∫ u in (0 : ℝ)..s, A u) ≤ sc xD N at ht
  change (∫ u in (0 : ℝ)..s, G u) ≤ sc xD N + (∫ u in (0 : ℝ)..s, B u) +
    (∫ u in (0 : ℝ)..s, C u)
  calc
    _ ≤ ∫ u in (0 : ℝ)..s, A u + B u + C u :=
      intervalIntegral.integral_mono_on hs.1 hG ((hA.add hB).add hC) (fun u _ => hcmp u)
    _ ≤ _ := by
      rw [intervalIntegral.integral_add (hA.add hB) hC, intervalIntegral.integral_add hA hB]
      exact add_le_add (add_le_add ht le_rfl) le_rfl

#print axioms lngB_ext_three

end ChaosF.Proofs
