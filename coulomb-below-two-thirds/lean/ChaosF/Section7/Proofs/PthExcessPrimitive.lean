module

public import ChaosF.Section4.Proofs.PointwiseDuhamel

/-! # A primitive bound for the time-weighted marker integral -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory

theorem pth_excess_primitive (a b s t H B : ℝ) (hab : a ≤ b) (hs : s ∈ Icc a b)
    (hH : 0 ≤ H) (hB : 0 ≤ B) (hl : b - a ≤ H) (ht : ∀ u ∈ Icc a b, |t - u| ≤ 4 * H)
    (Y : ℝ → Pos) (hc : ContinuousOn Y (Icc a b))
    (hp : ∀ u ∈ Icc a b, ‖∫ v in s..u, Y v‖ ≤ B) :
    ‖∫ u in a..b, (t - u) • Y u‖ ≤ 9 * H * B := by
  let Yc := fun u => Y (max a (min u b))
  have hmem (u : ℝ) : max a (min u b) ∈ Icc a b :=
    ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have hcont : Continuous Yc :=
    hc.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) hmem
  have he (u : ℝ) (hu : u ∈ Icc a b) : Yc u = Y u := by
    simp only [Yc, min_eq_left hu.2, max_eq_right hu.1]
  let V := fun u => ∫ v in s..u, Yc v
  have hVd (u : ℝ) : HasDerivAt V (Yc u) u :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
      hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  have hVp (u : ℝ) (hu : u ∈ Icc a b) : ‖V u‖ ≤ B := by
    have hEq : V u = ∫ v in s..u, Y v := intervalIntegral.integral_congr
      (fun v hv => he v (uIcc_subset_Icc hs hu hv))
    rw [hEq]
    exact hp u hu
  have hdt (u : ℝ) : HasDerivAt (fun v : ℝ => t - v) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub t
  have hib := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivWithinAt
    (fun u _ => (hdt u).hasDerivWithinAt) (fun u _ => (hVd u).hasDerivWithinAt)
    (continuous_const.intervalIntegrable a b) (hcont.intervalIntegrable a b)
  change (∫ u in a..b, (t - u) • Yc u) =
    (t - b) • V b - (t - a) • V a - ∫ u in a..b, (-1 : ℝ) • V u at hib
  simp only [neg_smul, one_smul, intervalIntegral.integral_neg, sub_neg_eq_add] at hib
  have hEq : (∫ u in a..b, (t - u) • Y u) = ∫ u in a..b, (t - u) • Yc u := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hab] at hu
    rw [he u hu]
  have hterm (u : ℝ) (hu : u ∈ Icc a b) : ‖(t - u) • V u‖ ≤ (4 * H) * B := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (ht u hu) (hVp u hu) (norm_nonneg _) (mul_nonneg (by norm_num) hH)
  have hVint : ‖∫ u in a..b, V u‖ ≤ B * H := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a) (b := b) (C := B) (fun u hu => hVp u (uIoc_subset_uIcc.trans (by rw [uIcc_of_le hab]) hu))).trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    exact mul_le_mul_of_nonneg_left hl hB
  rw [hEq, hib]
  calc
    _ ≤ ‖(t - b) • V b‖ + ‖(t - a) • V a‖ + ‖∫ u in a..b, V u‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (4 * H) * B + (4 * H) * B + B * H :=
      add_le_add (add_le_add (hterm b ⟨hab, le_rfl⟩) (hterm a ⟨le_rfl, hab⟩)) hVint
    _ = _ := by ring

end ChaosF.Proofs
