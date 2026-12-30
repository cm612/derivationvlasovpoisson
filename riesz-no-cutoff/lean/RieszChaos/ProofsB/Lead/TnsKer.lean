module

public import RieszChaos.ProofsB.Lead.TnsInt
public import RieszChaos.ProofsB.Lead.TnsPlane3
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

@[expose] public section
open MeasureTheory Set Real
open scoped ENNReal
namespace RieszChaos.ProofsB

lemma tns_pow_id {r : ℝ} (hr : 0 < r) : (1 / r ^ 2) ^ (3 / 2 : ℝ) = r ^ (-(1 + 2) : ℝ) := by
  have h3 : (r ^ 2 : ℝ) ^ (3 / 2 : ℝ) = r ^ (3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; norm_num
  rw [one_div, Real.inv_rpow (sq_nonneg r), h3, Real.rpow_neg hr.le]
  norm_num

lemma tns_gam {y : EuclideanSpace ℝ (Fin 3)} (hy : y ≠ 0) :
    ∫ s in Ioi (0 : ℝ), s ^ (1 / 2 : ℝ) * exp (-(s * ‖y‖ ^ 2))
      = (√π / 2) * ‖y‖ ^ (-(1 + 2) : ℝ) := by
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hR : 0 < ‖y‖ ^ 2 := pow_pos hn 2
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := 3 / 2) (r := ‖y‖ ^ 2)
    (by norm_num) hR
  rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] at h
  have e : ∫ s in Ioi (0 : ℝ), s ^ (1 / 2 : ℝ) * exp (-(s * ‖y‖ ^ 2))
      = ∫ s in Ioi (0 : ℝ), s ^ (1 / 2 : ℝ) * exp (-(‖y‖ ^ 2 * s)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
    rw [mul_comm s]
  rw [e, h, tns_pow_id hn, tns_gamma_three_half]
  ring

/-- The `s`-representation weight of the kernel in the direction `a`. -/
noncomputable def tns_A (a y : EuclideanSpace ℝ (Fin 3)) (s : ℝ) : ℝ :=
  inner ℝ a y * ((2 / √π) * (s ^ (1 / 2 : ℝ) * exp (-(s * ‖y‖ ^ 2))))

lemma tns_A_int (a y : EuclideanSpace ℝ (Fin 3)) :
    IntegrableOn (fun s => tns_A a y s) (Ioi 0) := by
  by_cases hy : y = 0
  · subst hy
    simp [tns_A]
  · have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1 / 2)
      (b := ‖y‖ ^ 2) (by norm_num) one_pos (pow_pos hn 2)
    have h2 : IntegrableOn (fun x : ℝ => (inner ℝ a y * (2 / √π)) *
        (x ^ (1 / 2 : ℝ) * exp (-(‖y‖ ^ 2) * x ^ (1 : ℝ)))) (Ioi 0) :=
      h.const_mul _
    refine IntegrableOn.congr_fun h2 ?_ measurableSet_Ioi
    intro x _
    simp only [tns_A, Real.rpow_one]
    ring_nf

lemma tns_A_intval (a y : EuclideanSpace ℝ (Fin 3)) :
    ∫ s in Ioi (0 : ℝ), tns_A a y s = inner ℝ a (rieszKernel 2 y) := by
  by_cases hy : y = 0
  · subst hy
    simp [tns_A, rieszKernel_zero]
  · have hs : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have e : ∫ s in Ioi (0 : ℝ), tns_A a y s
        = inner ℝ a y * ((2 / √π) * ∫ s in Ioi (0 : ℝ), s ^ (1 / 2 : ℝ) * exp (-(s * ‖y‖ ^ 2))) := by
      unfold tns_A
      rw [integral_const_mul, integral_const_mul]
    rw [e, tns_gam hy, rieszKernel_of_ne_zero 2 hy, real_inner_smul_right]
    field_simp

lemma tns_norm_intval (a y : EuclideanSpace ℝ (Fin 3)) :
    ∫ s in Ioi (0 : ℝ), ‖tns_A a y s‖ = ‖inner ℝ a (rieszKernel 2 y)‖ := by
  by_cases hy : y = 0
  · subst hy
    simp [tns_A, rieszKernel_zero]
  · have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hs : (0 : ℝ) < √π := Real.sqrt_pos.mpr Real.pi_pos
    have hpt : ∀ s ∈ Ioi (0 : ℝ), ‖tns_A a y s‖
        = |inner ℝ a y| * ((2 / √π) * (s ^ (1 / 2 : ℝ) * exp (-(s * ‖y‖ ^ 2)))) := by
      intro s hs'
      have hs'' : (0 : ℝ) < s := hs'
      have hnn : 0 ≤ (2 / √π) * (s ^ (1 / 2 : ℝ) * exp (-(s * ‖y‖ ^ 2))) :=
        mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg hs''.le _) (exp_pos _).le)
      unfold tns_A
      rw [norm_mul, Real.norm_of_nonneg hnn, Real.norm_eq_abs]
    rw [setIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ))) hpt,
      integral_const_mul, integral_const_mul, tns_gam hy]
    rw [rieszKernel_of_ne_zero 2 hy, real_inner_smul_right, norm_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _), Real.norm_eq_abs]
    field_simp

lemma tns_K_prod_int (a b : EuclideanSpace ℝ (Fin 3)) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ≠ 0) :
    Integrable (fun y : EuclideanSpace ℝ (Fin 3) =>
      inner ℝ a (rieszKernel 2 y) * inner ℝ b (rieszKernel 2 (y + q))) := by
  have hd : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hF := tns_F0_int hd
  have hFq : Integrable (fun y : EuclideanSpace ℝ (Fin 3) =>
      ‖y + q‖ ^ (-2 : ℝ) * (‖y + q‖ + ‖q‖) ^ (-2 : ℝ)) := hF.comp_add_right q
  have hbound := ((hF.add hFq).const_mul 8).const_mul (‖a‖ * ‖b‖)
  refine Integrable.mono' hbound ?_ ?_
  · apply Measurable.aestronglyMeasurable
    exact (Measurable.inner measurable_const tns_K_meas).mul
      (Measurable.inner measurable_const (tns_K_meas.comp (measurable_id.add_const q)))
  · refine Filter.Eventually.of_forall fun y => ?_
    have h1 : ‖inner ℝ a (rieszKernel 2 y)‖ ≤ ‖a‖ * ‖y‖ ^ (-2 : ℝ) := by
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (tns_K_norm_le y) (norm_nonneg a))
    have h2 : ‖inner ℝ b (rieszKernel 2 (y + q))‖ ≤ ‖b‖ * ‖y + q‖ ^ (-2 : ℝ) := by
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (tns_K_norm_le (y + q)) (norm_nonneg b))
    have hxz : ‖q‖ ≤ ‖y‖ + ‖y + q‖ := by
      have := norm_sub_le (y + q) y
      rw [add_sub_cancel_left] at this
      linarith
    have hkey := tns_key_ineq (norm_nonneg y) (norm_nonneg (y + q)) hd hxz
    rw [norm_mul]
    calc ‖inner ℝ a (rieszKernel 2 y)‖ * ‖inner ℝ b (rieszKernel 2 (y + q))‖
        ≤ (‖a‖ * ‖y‖ ^ (-2 : ℝ)) * (‖b‖ * ‖y + q‖ ^ (-2 : ℝ)) :=
          mul_le_mul h1 h2 (norm_nonneg _)
            (mul_nonneg (norm_nonneg a) (tns_rpow_m2_nonneg (norm_nonneg y)))
      _ = ‖a‖ * ‖b‖ * (‖y‖ ^ (-2 : ℝ) * ‖y + q‖ ^ (-2 : ℝ)) := by ring
      _ ≤ ‖a‖ * ‖b‖ * (8 * (‖y‖ ^ (-2 : ℝ) * (‖y‖ + ‖q‖) ^ (-2 : ℝ)
            + ‖y + q‖ ^ (-2 : ℝ) * (‖y + q‖ + ‖q‖) ^ (-2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hkey (mul_nonneg (norm_nonneg a) (norm_nonneg b))
      _ = ‖a‖ * ‖b‖ * (8 * (‖y‖ ^ (-2 : ℝ) * (‖y‖ + ‖q‖) ^ (-2 : ℝ)
            + ‖y + q‖ ^ (-2 : ℝ) * (‖y + q‖ + ‖q‖) ^ (-2 : ℝ))) := rfl

end RieszChaos.ProofsB
