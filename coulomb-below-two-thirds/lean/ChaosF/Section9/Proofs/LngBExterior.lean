module

public import ChaosF.Section9.Proofs.LngBGroupImpulse
public import ChaosF.Section9.Proofs.LngBSubsystem

/-! # Exterior acceleration of a single long group up to entry -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set MeasureTheory Classical

variable {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}

private lemma lngB_ext_split (D : Block N) (i : Fin N) (u : ℝ) :
    ‖lngB_exterior D (grp D i) u i‖ ≤
      (∑ l ∈ Finset.univ.filter (fun l => l ∉ grp D i ∧ D.r u i l ≤ sc xb N), D.F u i l) +
      ∑ l ∈ Finset.univ.filter (fun l => l ≠ i ∧ sc xb N < D.r u l i), D.F u l i := by
  refine (lngB_ext_point D _ _ _ (lngA_grp_self D i)).trans ?_
  let A := Finset.univ.filter (fun l => l ∉ grp D i)
  rw [← Finset.sum_filter_add_sum_filter_not A (fun l => D.r u i l ≤ sc xb N)]
  refine add_le_add (le_of_eq (Finset.sum_congr ?_ (fun _ _ => rfl))) ?_
  · ext l
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
  · calc
      _ = ∑ l ∈ A.filter (fun l => ¬D.r u i l ≤ sc xb N), D.F u l i := by
        refine Finset.sum_congr rfl fun l _ => ?_
        unfold Block.F Sparse.pairF
        rw [← neg_sub (D.γ u l).1 (D.γ u i).1, xt_coreForce_neg, norm_neg]
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro l hl
          obtain ⟨hl', hlt⟩ := Finset.mem_filter.mp hl
          have hne : l ≠ i := fun he => (Finset.mem_filter.mp hl').2 (he.symm ▸ lngA_grp_self D i)
          rw [Block.r, norm_sub_rev] at hlt
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, lt_of_not_ge hlt⟩
        · intro l _ _
          unfold Block.F Sparse.pairF charge
          positivity

lemma lngB_ext_integral (hN : 2 ≤ N) (D : Block N) (hD : Physical D T pad f)
    (P : Pm) (hforce : ForceTests P D f) (H : Entries N) (hh : IsHistory D H)
    (i : Fin N) {t : ℝ} (ht : t ∈ Icc 0 D.tf) (he : t ≤ entry D H i) :
    (∫ u in (0 : ℝ)..t, ‖lngB_exterior D (grp D i) u i‖) ≤
      sc xD N + P.Lc N * (t + (N : ℝ) ^ (-10 : ℝ)) := by
  have hsub : Icc 0 t ⊆ Icc 0 D.tf := Icc_subset_Icc_right ht.2
  have hnear : IntervalIntegrable (fun v => ∑ l ∈ Finset.univ.filter
      (fun l => l ∉ grp D i ∧ D.r v i l ≤ sc xb N), D.F v i l) volume 0 t := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (IntegrableOn.mono_set ?_ hsub)
    refine omi_filter_cont (fun v l => D.F v i l) (fun v l => l ∉ grp D i ∧ D.r v i l ≤ sc xb N)
      (lngA_phys_F D hD hN i) ?_
    intro l
    by_cases hl : l ∈ grp D i
    · simp [hl]
    · simpa only [hl, not_false_eq_true, true_and] using (lngA_closed_r D hD i l (sc xb N)).measurableSet
  have hfar : IntervalIntegrable (fun v => ∑ l ∈ Finset.univ.filter
      (fun l => l ≠ i ∧ sc xb N < D.r v l i), D.F v l i) volume 0 t := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (IntegrableOn.mono_set ?_ hsub)
    refine omi_filter_cont (fun v l => D.F v l i) (fun v l => l ≠ i ∧ sc xb N < D.r v l i)
      (fun l => lngA_phys_F D hD hN l i) ?_
    intro l
    by_cases hl : l = i
    · simp [hl]
    · have hset := (show MeasurableSet (Icc 0 D.tf) from measurableSet_Icc).diff (lngA_closed_r D hD l i (sc xb N)).measurableSet
      convert hset using 1
      ext v
      simp only [mem_inter_iff, mem_setOf_eq, mem_sdiff, ne_eq, hl, not_false_eq_true, true_and]
      rw [← not_le]
      tauto
  have hs := lngB_subsystem hN D hD (grp D i) ht
  have hi : IntervalIntegrable (fun u => ‖lngB_exterior D (grp D i) u i‖) volume 0 t := (hs.exterior i (lngA_grp_self D i)).norm.intervalIntegrable_of_Icc ht.1
  have hb := lngB_imp_le D hD hN H hh ht i he
  rw [imp, min_eq_left he] at hb
  have hc := hforce.absolute i 0 ⟨le_rfl, hD.range.1⟩ t ht
  rw [sub_zero] at hc
  refine (intervalIntegral.integral_mono_on ht.1 hi (hnear.add hfar)
    (fun v _ => lngB_ext_split D i v)).trans ?_
  rw [intervalIntegral.integral_add hnear hfar]
  exact add_le_add hb hc

theorem lngB_group_exterior (hN : 2 ≤ N) (D : Block N) (hD : Physical D T pad f)
    (P : Pm) (hforce : ForceTests P D f) (H : Entries N) (hh : IsHistory D H)
    (j : Fin N) {t : ℝ} (ht : t ∈ Icc 0 D.tf) (he : t ≤ entry D H j) :
    (∫ u in (0 : ℝ)..t, ∑ i ∈ grp D j, ‖lngB_exterior D (grp D j) u i‖) ≤
      ((grp D j).card : ℝ) * (sc xD N + P.Lc N * (t + (N : ℝ) ^ (-10 : ℝ))) := by
  have hs := lngB_subsystem hN D hD (grp D j) ht
  rw [intervalIntegral.integral_finsetSum (f := fun i u => ‖lngB_exterior D (grp D j) u i‖)
    (fun i hi => (hs.exterior i hi).norm.intervalIntegrable_of_Icc ht.1)]
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun i hi => ?_
  have hei : t ≤ entry D H i := by rwa [lngB_group_entry D hD.omitted H hi]
  have hc := lngB_ext_integral hN D hD P hforce H hh i ht hei
  rwa [lngA_grp_eq D hi] at hc

end ChaosF.Proofs
