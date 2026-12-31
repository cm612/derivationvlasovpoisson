module

public import VPFPChaos.Tracking.A1.Cylinder
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Block A1: elementary angular integrals for the Coulomb field

This file evaluates the spherical angular integrals of `|x - y|⁻¹` and of the first
component of `kC (x - y)` over the cosine parameter on `(-1, 1)`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A1

open CoulombCutoff MeasureTheory Set Real
open scoped NNReal ENNReal

/-- The radial distance squared `u(t) = r² + R² - 2rR t`. -/
noncomputable def trkA1_u (r R t : ℝ) : ℝ := r ^ 2 + R ^ 2 - 2 * r * R * t

/-- Nonnegativity of `u` on `[-1, 1]` for positive radii. -/
lemma trkA1_u_nonneg {r R : ℝ} (hr : 0 < r) (hR : 0 < R) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    0 ≤ trkA1_u r R t := by
  unfold trkA1_u
  have hprod : 0 ≤ r * R := mul_pos hr hR |>.le
  have ht1 : t ≤ 1 := ht.2
  have : 2 * r * R * t ≤ 2 * r * R := by nlinarith
  have hsq : 0 ≤ (r - R) ^ 2 := sq_nonneg _
  nlinarith

/-- Continuity of `u` in the cosine parameter. -/
lemma trkA1_u_continuous (r R : ℝ) : Continuous fun t : ℝ => trkA1_u r R t := by
  unfold trkA1_u
  fun_prop

/-- Strict positivity of `u` on `(-1, 1)` for positive radii. -/
lemma trkA1_u_pos {r R : ℝ} (hr : 0 < r) (hR : 0 < R) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    0 < trkA1_u r R t := by
  unfold trkA1_u
  have h1 : t < 1 := ht.2
  have hprod : 0 < r * R := mul_pos hr hR
  have : 2 * r * R * t < 2 * r * R := by nlinarith
  have hsq : 0 ≤ (r - R) ^ 2 := sq_nonneg _
  nlinarith

/-- Elementary angular integral of the Newton potential over a sphere chord. -/
lemma trkA1_angular_potential {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    ∫ t in (-1 : ℝ)..1, (Real.sqrt (trkA1_u r R t))⁻¹ = 2 / max r R := by
  let F : ℝ → ℝ := fun t => -(Real.sqrt (trkA1_u r R t)) / (r * R)
  have hderiv : ∀ t ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt F ((Real.sqrt (trkA1_u r R t))⁻¹) t := by
    intro t ht
    have hu_pos : 0 < trkA1_u r R t := trkA1_u_pos hr hR ht
    have hdu : HasDerivAt (fun t : ℝ => trkA1_u r R t) (-(2 * r * R)) t := by
      have h0 : HasDerivAt (fun t : ℝ => r ^ 2 + R ^ 2) 0 t := hasDerivAt_const t _
      have h1 : HasDerivAt (fun t : ℝ => 2 * r * R * t) (2 * r * R) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * r * R)
      have hsub := h0.sub h1
      convert hsub using 1
      · ext s; simp [trkA1_u]
      · ring
    have hsq := hdu.sqrt (ne_of_gt hu_pos)
    have h := hsq.neg.div_const (r * R)
    convert h using 1
    field_simp [hr.ne', hR.ne', ne_of_gt (Real.sqrt_pos.mpr hu_pos)]
  have hcontIcc : ContinuousOn F (Icc (-1 : ℝ) 1) := by
    have : Continuous F := by
      unfold F
      exact ((trkA1_u_continuous r R).sqrt).neg.div_const (r * R)
    exact this.continuousOn.mono (subset_univ _)
  have hcont : ContinuousOn F (uIcc (-1 : ℝ) 1) := by
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact hcontIcc
  have hpos : ∀ t ∈ Ioo (min (-1 : ℝ) 1) (max (-1 : ℝ) 1),
      0 ≤ (Real.sqrt (trkA1_u r R t))⁻¹ := by
    intro t ht
    rw [min_eq_left (by norm_num : (-1 : ℝ) ≤ 1),
      max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    exact inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hint : IntervalIntegrable (fun t => (Real.sqrt (trkA1_u r R t))⁻¹) volume (-1) 1 := by
    refine intervalIntegral.intervalIntegrable_deriv_of_nonneg hcont ?_ hpos
    intro t ht
    rw [min_eq_left (by norm_num : (-1 : ℝ) ≤ 1),
      max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    exact hderiv t ht
  have hmain := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num : (-1 : ℝ) ≤ 1) hcontIcc ?_ hint
  · rw [hmain]
    unfold F trkA1_u
    have h1 : Real.sqrt (r ^ 2 + R ^ 2 - 2 * r * R * 1) = |r - R| := by
      rw [show r ^ 2 + R ^ 2 - 2 * r * R * 1 = (r - R) ^ 2 by ring, Real.sqrt_sq_eq_abs]
    have h2 : Real.sqrt (r ^ 2 + R ^ 2 - 2 * r * R * (-1)) = r + R := by
      rw [show r ^ 2 + R ^ 2 - 2 * r * R * (-1) = (r + R) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    rw [h1, h2]
    rcases le_total r R with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle), max_eq_right hle]
      field_simp [hr.ne', hR.ne']
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hle), max_eq_left hle]
      field_simp [hr.ne', hR.ne']
      ring
  · intro t ht
    exact hderiv t ht

/-- Elementary angular integral of the first component of the Coulomb field. -/
lemma trkA1_angular_field {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (hne : r ≠ R) :
    ∫ t in (-1 : ℝ)..1,
        (r - R * t) * ((Real.sqrt (trkA1_u r R t)) ^ 3)⁻¹ =
      if R < r then 2 / r ^ 2 else 0 := by
  let F : ℝ → ℝ := fun t => (r * t - R) / (r ^ 2 * Real.sqrt (trkA1_u r R t))
  have hu_pos_all : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < trkA1_u r R t := by
    intro t ht
    unfold trkA1_u
    -- at t=1 equals (r-R)^2 > 0 because r ≠ R
    have hsq : 0 < (r - R) ^ 2 := by
      rcases lt_or_gt_of_ne hne with h | h
      · nlinarith [sub_pos.mpr h]
      · nlinarith [sub_pos.mpr h]
    have : 2 * r * R * t ≤ 2 * r * R * 1 := by
      have hprod : 0 < 2 * r * R := by positivity
      nlinarith [ht.2]
    nlinarith
  have hderiv : ∀ t ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt F ((r - R * t) * ((Real.sqrt (trkA1_u r R t)) ^ 3)⁻¹) t := by
    intro t ht
    have hu_pos : 0 < trkA1_u r R t := trkA1_u_pos hr hR ht
    have hsqrt_ne : Real.sqrt (trkA1_u r R t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hu_pos)
    have hdu : HasDerivAt (fun t : ℝ => trkA1_u r R t) (-(2 * r * R)) t := by
      have h0 : HasDerivAt (fun t : ℝ => r ^ 2 + R ^ 2) 0 t := hasDerivAt_const t _
      have h1 : HasDerivAt (fun t : ℝ => 2 * r * R * t) (2 * r * R) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * r * R)
      have hsub := h0.sub h1
      convert hsub using 1
      · ext s; simp [trkA1_u]
      · ring
    have hsqrt := hdu.sqrt (ne_of_gt hu_pos)
    have hnum : HasDerivAt (fun t : ℝ => r * t - R) r t := by
      have h1 : HasDerivAt (fun t : ℝ => r * t) r t := by
        simpa using (hasDerivAt_id t).const_mul r
      simpa using h1.sub_const R
    have hden : HasDerivAt (fun t : ℝ => r ^ 2 * Real.sqrt (trkA1_u r R t))
        (r ^ 2 * (-(2 * r * R) / (2 * Real.sqrt (trkA1_u r R t)))) t :=
      hsqrt.const_mul (r ^ 2)
    have hquot := hnum.div hden (by positivity)
    convert hquot using 1
    field_simp [hr.ne', hsqrt_ne]
    rw [Real.sq_sqrt hu_pos.le]
    unfold trkA1_u
    ring
  have hcontIcc : ContinuousOn F (Icc (-1 : ℝ) 1) := by
    have hnum : ContinuousOn (fun t : ℝ => r * t - R) (Icc (-1 : ℝ) 1) := by fun_prop
    have hden : ContinuousOn (fun t : ℝ => r ^ 2 * Real.sqrt (trkA1_u r R t)) (Icc (-1 : ℝ) 1) :=
      continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn (trkA1_u_continuous r R).continuousOn)
    refine hnum.div hden ?_
    intro t ht
    exact mul_ne_zero (by positivity) (ne_of_gt (Real.sqrt_pos.mpr (hu_pos_all t ht)))
  have hcont : ContinuousOn F (uIcc (-1 : ℝ) 1) := by
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact hcontIcc
  have hint : IntervalIntegrable (fun t => (r - R * t) * ((Real.sqrt (trkA1_u r R t)) ^ 3)⁻¹)
      volume (-1) 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    refine ContinuousOn.mul ?_ ?_
    · fun_prop
    · refine ContinuousOn.inv₀ ?_ ?_
      · exact (Real.continuous_sqrt.comp_continuousOn
          (trkA1_u_continuous r R).continuousOn).pow 3
      · intro t ht
        have hu_pos := hu_pos_all t ht
        exact pow_ne_zero 3 (ne_of_gt (Real.sqrt_pos.mpr hu_pos))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num : (-1 : ℝ) ≤ 1) hcontIcc ?_ hint]
  · unfold F trkA1_u
    have h1 : Real.sqrt (r ^ 2 + R ^ 2 - 2 * r * R * 1) = |r - R| := by
      rw [show r ^ 2 + R ^ 2 - 2 * r * R * 1 = (r - R) ^ 2 by ring, Real.sqrt_sq_eq_abs]
    have h2 : Real.sqrt (r ^ 2 + R ^ 2 - 2 * r * R * (-1)) = r + R := by
      rw [show r ^ 2 + R ^ 2 - 2 * r * R * (-1) = (r + R) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    rw [h1, h2]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- r < R, so R > r: the integral is zero
      have hnot : ¬ R < r := by linarith
      rw [if_neg hnot]
      rw [abs_of_neg (sub_neg.mpr hlt)]
      field_simp [hr.ne']
      ring
    · -- R < r
      rw [if_pos hgt]
      rw [abs_of_pos (sub_pos.mpr hgt)]
      field_simp [hr.ne']
      ring
  · intro t ht
    exact hderiv t ht

/-- Integrability of the angular Newton-potential integrand on `(-1, 1)`. -/
lemma trkA1_angular_potential_integrable {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    IntervalIntegrable (fun t : ℝ => (Real.sqrt (trkA1_u r R t))⁻¹) volume (-1) 1 := by
  let F : ℝ → ℝ := fun t => -(Real.sqrt (trkA1_u r R t)) / (r * R)
  have hderiv : ∀ t ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt F ((Real.sqrt (trkA1_u r R t))⁻¹) t := by
    intro t ht
    have hu_pos : 0 < trkA1_u r R t := trkA1_u_pos hr hR ht
    have hdu : HasDerivAt (fun t : ℝ => trkA1_u r R t) (-(2 * r * R)) t := by
      have h0 : HasDerivAt (fun t : ℝ => r ^ 2 + R ^ 2) 0 t := hasDerivAt_const t _
      have h1 : HasDerivAt (fun t : ℝ => 2 * r * R * t) (2 * r * R) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * r * R)
      have hsub := h0.sub h1
      convert hsub using 1
      · ext s; simp [trkA1_u]
      · ring
    have hsq := hdu.sqrt (ne_of_gt hu_pos)
    have h := hsq.neg.div_const (r * R)
    convert h using 1
    field_simp [hr.ne', hR.ne', ne_of_gt (Real.sqrt_pos.mpr hu_pos)]
  have hcontIcc : ContinuousOn F (Icc (-1 : ℝ) 1) := by
    have : Continuous F := by
      unfold F
      exact ((trkA1_u_continuous r R).sqrt).neg.div_const (r * R)
    exact this.continuousOn.mono (subset_univ _)
  have hcont : ContinuousOn F (uIcc (-1 : ℝ) 1) := by
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact hcontIcc
  have hpos : ∀ t ∈ Ioo (min (-1 : ℝ) 1) (max (-1 : ℝ) 1),
      0 ≤ (Real.sqrt (trkA1_u r R t))⁻¹ := by
    intro t ht
    rw [min_eq_left (by norm_num : (-1 : ℝ) ≤ 1),
      max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    exact inv_nonneg.mpr (Real.sqrt_nonneg _)
  refine intervalIntegral.intervalIntegrable_deriv_of_nonneg hcont ?_ hpos
  intro t ht
  rw [min_eq_left (by norm_num : (-1 : ℝ) ≤ 1),
    max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)] at ht
  exact hderiv t ht

/-- Integrability of the angular Coulomb-field integrand on `(-1, 1)`. -/
lemma trkA1_angular_field_integrable {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (hne : r ≠ R) :
    IntervalIntegrable (fun t : ℝ => (r - R * t) * ((Real.sqrt (trkA1_u r R t)) ^ 3)⁻¹)
      volume (-1) 1 := by
  have hu_pos_all : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < trkA1_u r R t := by
    intro t ht
    unfold trkA1_u
    have hsq : 0 < (r - R) ^ 2 := by
      rcases lt_or_gt_of_ne hne with h | h
      · nlinarith [sub_pos.mpr h]
      · nlinarith [sub_pos.mpr h]
    have : 2 * r * R * t ≤ 2 * r * R * 1 := by
      have hprod : 0 < 2 * r * R := by positivity
      nlinarith [ht.2]
    nlinarith
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  refine ContinuousOn.mul ?_ ?_
  · fun_prop
  · refine ContinuousOn.inv₀ ?_ ?_
    · exact (Real.continuous_sqrt.comp_continuousOn
        (trkA1_u_continuous r R).continuousOn).pow 3
    · intro t ht
      have hu_pos := hu_pos_all t ht
      exact pow_ne_zero 3 (ne_of_gt (Real.sqrt_pos.mpr hu_pos))


end VPFPChaos.Tracking.A1
