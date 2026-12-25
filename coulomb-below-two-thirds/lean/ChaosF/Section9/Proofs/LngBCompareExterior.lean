module

public import ChaosF.Section9.Proofs.LngBCompareSplit
public import ChaosF.Section9.Proofs.LngBSubsystem
public import ChaosF.Section3.Proofs.RegBootVel
public import ChaosF.Section3.Proofs.RegHyp
public import ChaosF.Section3.Proofs.MkLargeD
public import ChaosF.Section3.Proofs.RegSeparation

/-! # Exterior impulse of an old group outside the old selected set -/

@[expose] public section

namespace ChaosF.Proofs

open S3 MeasureTheory Set Classical

variable {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}

noncomputable def lngB_compare_far (D : Block N) (u : ℝ) (i : Fin N) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ sc eb N < D.r u j i), D.F u j i

lemma lngB_compare_ext_point (D : Block N) (i : Fin N) (u : ℝ) :
    (∑ j ∈ D.grp i, ‖lngB_exterior D (D.grp i) u j‖) ≤
      (∑ j ∈ D.grp i, ∑ l ∈ Finset.univ.filter (fun l => l ∉ D.grp j ∧ D.r u j l ≤ sc eb N),
        D.F u j l) + ∑ j ∈ D.grp i, lngB_compare_far D u j := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj => (lngB_ext_point D _ u j hj).trans ?_
  let S := Finset.univ.filter (fun l => l ∉ D.grp i)
  rw [← Finset.sum_filter_add_sum_filter_not S (fun l => D.r u j l ≤ sc eb N)]
  refine add_le_add ?_ ?_
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun l _ _ => rg_F_nonneg D u j l
    intro l hl
    obtain ⟨hsub,hr⟩ := Finset.mem_filter.mp hl
    rw [rh_grp_eq D hj]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hsub).2,hr⟩
  · unfold lngB_compare_far
    refine (Finset.sum_congr rfl (fun l _ => rbv_F_symm D u j l)).le.trans ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun l _ _ => rg_F_nonneg D u l j
    intro l hl
    obtain ⟨hsub,hr⟩ := Finset.mem_filter.mp hl
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · rintro rfl
      exact (Finset.mem_filter.mp hsub).2 hj
    · rw [rbv_r_symm D u l j]
      exact lt_of_not_ge hr

lemma lngB_compare_far_int (hN : 2 ≤ N) (D : Block N) (hD : D.Physical T pad f)
    (i : Fin N) : IntervalIntegrable (fun u => lngB_compare_far D u i) volume 0 D.tf := by
  refine (intervalIntegrable_iff_integrableOn_Icc_of_le hD.range.1).mpr ?_
  refine omi_filter_cont (fun u j => D.F u j i) (fun u j => j ≠ i ∧ sc eb N < D.r u j i)
    (fun j => phys_F D hD hN j i) ?_
  intro j
  by_cases hji : j = i
  · simp [hji]
  convert measurableSet_Icc.diff (closed_r D hD hN j i (sc eb N)).measurableSet using 1
  ext v
  simp [hji, not_le]
  tauto

theorem lngB_compare_ext_sum (hN : 2 ≤ N) (D : Block N) (hD : D.Physical T pad f)
    (i : Fin N) (K M : ℝ)
    (hfar : ∀ j, (∫ u in (0 : ℝ)..D.tf, lngB_compare_far D u j) ≤ M)
    (hnear :
      let G := fun u => ∑ j ∈ D.grp i, ∑ l ∈ Finset.univ.filter (fun l => l ∉ D.grp j ∧ D.r u j l ≤ sc eb N), D.F u j l
      IntervalIntegrable G volume 0 D.tf ∧ (∫ u in (0 : ℝ)..D.tf, G u) ≤ K) :
    (∫ u in (0 : ℝ)..D.tf, ∑ j ∈ D.grp i, ‖lngB_exterior D (D.grp i) u j‖) ≤
      K + ((D.grp i).card : ℝ) * M := by
  have hi : IntervalIntegrable (fun u => ∑ j ∈ D.grp i, ‖lngB_exterior D (D.grp i) u j‖)
      volume 0 D.tf := by
    refine (continuousOn_finsetSum _ fun j hj => ?_).intervalIntegrable_of_Icc hD.range.1
    apply ContinuousOn.norm
    unfold lngB_exterior
    refine mkl_force_cont hD.cut.smooth.continuousOn (block_eps_pos D hN) hD.system _ j ?_
    intro l hl he
    exact (Finset.mem_filter.mp hl).2 (he.symm ▸ hj)
  have hf := lngB_compare_far_int hN D hD
  have hf' := mkl_ii_sum (D.grp i) (fun j u => lngB_compare_far D u j) (fun j _ => hf j)
  have h := intervalIntegral.integral_mono_on hD.range.1 hi (hnear.1.add hf')
    (fun u _ => lngB_compare_ext_point D i u)
  rw [intervalIntegral.integral_add hnear.1 hf',
    intervalIntegral.integral_finsetSum (f := fun j u => lngB_compare_far D u j) (fun j _ => hf j)] at h
  refine h.trans (add_le_add hnear.2 ?_)
  rw [← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ M (fun j _ => hfar j)

end ChaosF.Proofs
