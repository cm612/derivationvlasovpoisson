module

public import RieszChaos.ProofsB.VarSup.ProcessGradW

/-! # Weighted integration and interpolation -/

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set Filter
open scoped ENNReal

theorem mthree_weighted_row {μ : Measure Phase} {A : Set Phase}
    (hA : MeasurableSet A) {W : Phase → ℝ} (hm : Measurable W)
    (hw : ∀ y, 0 ≤ W y) {a b c U V : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hU : (∫⁻ y, ENNReal.ofReal (A.indicator W y) ∂μ) ≤ ENNReal.ofReal U)
    (hV : (∫⁻ y, ENNReal.ofReal (W y) ∂μ) ≤ ENNReal.ofReal V)
    (hU0 : 0 ≤ U) (hV0 : 0 ≤ V) :
    (∫⁻ y, ENNReal.ofReal (a * (b * A.indicator (fun _ => (1 : ℝ)) y + c) * W y) ∂μ) ≤
      ENNReal.ofReal (a * b * U + a * c * V) := by
  have heq (y : Phase) :
      a * (b * A.indicator (fun _ => (1 : ℝ)) y + c) * W y =
        a * b * A.indicator W y + a * c * W y := by
    by_cases hy : y ∈ A
    · rw [indicator_of_mem hy, indicator_of_mem hy]
      ring
    · rw [indicator_of_notMem hy, indicator_of_notMem hy]
      ring
  have hp (y : Phase) :
      ENNReal.ofReal (a * (b * A.indicator (fun _ => (1 : ℝ)) y + c) * W y) =
        ENNReal.ofReal (a*b) * ENNReal.ofReal (A.indicator W y) +
          ENNReal.ofReal (a*c) * ENNReal.ofReal (W y) := by
    rw [heq, ENNReal.ofReal_add
      (mul_nonneg (mul_nonneg ha hb) (indicator_nonneg (fun y _ => hw y) y))
      (mul_nonneg (mul_nonneg ha hc) (hw y)),
      ENNReal.ofReal_mul (mul_nonneg ha hb), ENNReal.ofReal_mul (mul_nonneg ha hc)]
  simp_rw [hp]
  have hmA : Measurable (fun y => ENNReal.ofReal (a*b) *
      ENNReal.ofReal (A.indicator W y)) :=
    measurable_const.mul (hm.indicator hA).ennreal_ofReal
  rw [lintegral_add_left hmA,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc
    _ ≤ ENNReal.ofReal (a * b) * ENNReal.ofReal U +
        ENNReal.ofReal (a * c) * ENNReal.ofReal V :=
      add_le_add (mul_le_mul_right hU _) (mul_le_mul_right hV _)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (mul_nonneg ha hb), ← ENNReal.ofReal_mul (mul_nonneg ha hc),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]

theorem mthree_weighted_time {h d a b : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hd : 0 < d) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫⁻ u in Ioc (0 : ℝ) h, ENNReal.ofReal (a * u ^ (-1 + d) + b)) ≤
      ENNReal.ofReal (a / d + b) := by
  have hI := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := h)
    (r := -1 + d) (by linarith : -1 < -1 + d)
  have hI' := hI.1
  have hnn : ∀ᵐ u ∂(volume.restrict (Ioc (0 : ℝ) h)), 0 ≤ a * u ^ (-1 + d) + b := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u (hu : u ∈ Ioc (0 : ℝ) h)
    exact add_nonneg (mul_nonneg ha (Real.rpow_nonneg hu.1.le _)) hb
  have hconv := ofReal_integral_eq_lintegral_ofReal
    ((hI'.const_mul a).add (integrable_const b)) hnn
  simp only [Pi.add_apply] at hconv
  rw [← hconv,
    integral_add (hI'.const_mul a) (integrable_const b), integral_const_mul, integral_const,
    measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le hh.le, sub_zero, smul_eq_mul,
    ← intervalIntegral.integral_of_le hh.le, integral_rpow (.inl (by linarith : -1 < -1+d)),
    show (-1+d+1 : ℝ) = d by ring, Real.zero_rpow hd.ne', sub_zero]
  apply ENNReal.ofReal_le_ofReal
  have h := Real.rpow_le_one hh.le hh1 hd.le
  calc
    _ ≤ a * (1 / d) + 1 * b :=
      add_le_add (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h hd.le) ha)
        (mul_le_mul_of_nonneg_right hh1 hb)
    _ = _ := by ring

theorem mthree_weighted_inv_le {r u θ : ℝ} (hr : 0 < r) (hu : 0 < u)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (r + u) ^ (-1 : ℝ) ≤ r ^ (-θ) * u ^ (-1 + θ) := by
  calc
    (r + u) ^ (-1 : ℝ) = (r + u) ^ (-θ) * (r + u) ^ (-1 + θ) := by
      rw [← Real.rpow_add (by positivity : 0 < r + u)]
      congr 1
      ring
    _ ≤ _ := mul_le_mul
      (Real.rpow_le_rpow_of_nonpos hr (by linarith) (by linarith))
      (Real.rpow_le_rpow_of_nonpos hu (by linarith) (by linarith))
      (by positivity) (by positivity)

end RieszChaos.ProofsB
