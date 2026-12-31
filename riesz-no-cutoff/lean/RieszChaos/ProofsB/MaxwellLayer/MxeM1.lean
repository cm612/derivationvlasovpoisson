module

public import RieszChaos.ProofsB.MaxwellLayer.MxwDefs
public import RieszChaos.ProofsB.MaxwellLayer.MxeB
public import RieszChaos.ProofsB.MaxwellLayer.MxeC
public import RieszChaos.ProofsB.MaxwellLayer.MxkB1
public import RieszChaos.ProofsB.MaxwellLayer.MxkB2
public import RieszChaos.ProofsB.MaxwellLayer.MxkB3
public import RieszChaos.ProofsB.MaxwellLayer.MxkD2
public import RieszChaos.ProofsB.KernelGeometry

/-! # Moment bounds for the Maxwellian profile: weights, majorant and radial integrals

The density is majorised by a product of weights `(1 + |y|²)^(-4)` in position and velocity,
which gives the uniform integrals used for the moments of `W` (`StepMoments`). -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw

/-- The weight `(1 + ‖y‖²)^(-4)` on `Pos`. -/
noncomputable def mxeW4 (y : Pos) : ℝ := (1 + ‖y‖ ^ 2) ^ (-(4 : ℝ))

lemma mxeW4_eq (y : Pos) : mxeW4 y = ((1 + ‖y‖ ^ 2) ^ 4)⁻¹ := by
  unfold mxeW4
  rw [Real.rpow_neg (by positivity)]
  norm_num

lemma mxeW4_nonneg (y : Pos) : 0 ≤ mxeW4 y := by
  unfold mxeW4
  positivity

lemma mxeW4_le_one (y : Pos) : mxeW4 y ≤ 1 := by
  unfold mxeW4
  exact Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (by positivity)) (by norm_num)

lemma mxeW4_measurable : Measurable mxeW4 := by
  unfold mxeW4
  exact (measurable_const.add (measurable_norm.pow_const 2)).pow_const _

lemma mxeW4_integrable : Integrable mxeW4 (volume : Measure Pos) := by
  have hd : (Module.finrank ℝ Pos : ℝ) < 8 := by
    rw [RieszChaos.Geometry.finrank_pos_eq_three]; norm_num
  have h := integrable_rpow_neg_one_add_norm_sq (E := Pos) (μ := (volume : Measure Pos)) (r := 8) hd
  have e : (fun x : Pos => ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(8 : ℝ) / 2)) = mxeW4 := by
    funext x
    unfold mxeW4
    norm_num
  rw [← e]
  exact h

/-- The lower integral of `W4` is finite. -/
lemma mxeW4_lintegral_lt_top : ∫⁻ v : Pos, ENNReal.ofReal (mxeW4 v) < ⊤ := by
  have h := mxeW4_integrable.hasFiniteIntegral
  unfold HasFiniteIntegral at h
  simpa [Real.eNorm_of_nonneg (mxeW4_nonneg _)] using h

/-- Majorant: the density is bounded by `A W4(x) W4(v)` on the profile time interval. -/
lemma mxe_m1_major {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      f t z ≤ A * (mxeW4 z.1 * mxeW4 z.2) := by
  obtain ⟨C, hC, H⟩ := h.schwartz.bound 0 16
  refine ⟨C, hC, fun t ht z => ?_⟩
  have h1 := H t ht z
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
  have hbr : japaneseBracket z ^ 2 = 1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := mxk_bracket_sq z
  have ha : (1 : ℝ) ≤ 1 + ‖z.1‖ ^ 2 := le_add_of_nonneg_right (by positivity)
  have hb : (1 : ℝ) ≤ 1 + ‖z.2‖ ^ 2 := le_add_of_nonneg_right (by positivity)
  have hc : (1 + ‖z.1‖ ^ 2) * (1 + ‖z.2‖ ^ 2) ≤ (japaneseBracket z ^ 2) ^ 2 := by
    rw [hbr]
    nlinarith
  have hpos : 0 < ((1 + ‖z.1‖ ^ 2) * (1 + ‖z.2‖ ^ 2)) ^ 4 := by positivity
  have hle : ((1 + ‖z.1‖ ^ 2) * (1 + ‖z.2‖ ^ 2)) ^ 4 ≤ japaneseBracket z ^ 16 := by
    have h4 := pow_le_pow_left₀ (by positivity) hc 4
    calc ((1 + ‖z.1‖ ^ 2) * (1 + ‖z.2‖ ^ 2)) ^ 4 ≤ ((japaneseBracket z ^ 2) ^ 2) ^ 4 := h4
      _ = japaneseBracket z ^ 16 := by ring
  have hf1 : f t z * ((1 + ‖z.1‖ ^ 2) * (1 + ‖z.2‖ ^ 2)) ^ 4 ≤ C := by
    have hfa : f t z * ((1 + ‖z.1‖ ^ 2) * (1 + ‖z.2‖ ^ 2)) ^ 4 ≤
        |f t z| * japaneseBracket z ^ 16 :=
      mul_le_mul (le_abs_self _) hle hpos.le (abs_nonneg _)
    linarith
  have e : mxeW4 z.1 * mxeW4 z.2 = (((1 + ‖z.1‖ ^ 2) * (1 + ‖z.2‖ ^ 2)) ^ 4)⁻¹ := by
    rw [mxeW4_eq, mxeW4_eq, mul_pow, ← mul_inv]
  rw [e, ← div_eq_mul_inv, le_div_iff₀ hpos]
  simpa [mul_comm] using hf1

/-- Tonelli-type bound for a density majorised by `A W4(x) W4(v)`: the integral of
`f(z) w(v) h(x)` is bounded by `A (∫ W4 w)(∫ W4 h)`. -/
lemma mxe_m1_tonelli {f : ℝ → Phase → ℝ} {A : ℝ} {t : ℝ}
    (hmaj : ∀ z : Phase, f t z ≤ A * (mxeW4 z.1 * mxeW4 z.2))
    (hA : 0 ≤ A) (w h : Pos → ℝ≥0∞) (hw : Measurable w) (hh : Measurable h) :
    ∫⁻ z : Phase, ENNReal.ofReal (f t z) * (w z.2 * h z.1) ∂(volume : Measure Phase) ≤
      ENNReal.ofReal A * (∫⁻ v : Pos, ENNReal.ofReal (mxeW4 v) * w v) *
        ∫⁻ x : Pos, ENNReal.ofReal (mxeW4 x) * h x := by
  have hpt : ∀ z : Phase, ENNReal.ofReal (f t z) * (w z.2 * h z.1) ≤
      (ENNReal.ofReal (mxeW4 z.1) * h z.1) * (ENNReal.ofReal A * (ENNReal.ofReal (mxeW4 z.2) * w z.2)) := by
    intro z
    have h1 : ENNReal.ofReal (f t z) ≤ ENNReal.ofReal A * (ENNReal.ofReal (mxeW4 z.1) * ENNReal.ofReal (mxeW4 z.2)) := by
      rw [← ENNReal.ofReal_mul (mxeW4_nonneg _), ← ENNReal.ofReal_mul hA]
      exact ENNReal.ofReal_le_ofReal (hmaj z)
    calc ENNReal.ofReal (f t z) * (w z.2 * h z.1)
        ≤ (ENNReal.ofReal A * (ENNReal.ofReal (mxeW4 z.1) * ENNReal.ofReal (mxeW4 z.2))) *
            (w z.2 * h z.1) := mul_le_mul' h1 le_rfl
      _ = (ENNReal.ofReal (mxeW4 z.1) * h z.1) * (ENNReal.ofReal A * (ENNReal.ofReal (mxeW4 z.2) * w z.2)) := by
        ring
  rw [Measure.volume_eq_prod]
  refine (lintegral_mono hpt).trans ?_
  have hF : AEMeasurable (fun x : Pos => ENNReal.ofReal (mxeW4 x) * h x) volume :=
    ((mxeW4_measurable.ennreal_ofReal).mul hh).aemeasurable
  have hG : AEMeasurable (fun v : Pos => ENNReal.ofReal A * (ENNReal.ofReal (mxeW4 v) * w v)) volume :=
    (measurable_const.mul ((mxeW4_measurable.ennreal_ofReal).mul hw)).aemeasurable
  rw [lintegral_prod_mul hF hG, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  ring_nf
  exact le_rfl

/-- The `L¹` integral of the radial kernel `‖y‖^(-2)` over a ball, as an `ENNReal` integral. -/
lemma mxe_m1_ball_lintegral {R : ℝ} (hR : 0 < R) :
    ∫⁻ y in Metric.ball (0 : Pos) R, ENNReal.ofReal (‖y‖ ^ (-(2 : ℝ))) =
      ENNReal.ofReal (4 * Real.pi * R) := by
  have hint : IntegrableOn (fun y : Pos => ‖y‖ ^ (-(2 : ℝ))) (Metric.ball (0 : Pos) R) volume := by
    refine MeasureTheory.integrableOn_ball_of_norm_le_rpow (μ := volume)
      (f := fun y : Pos => ‖y‖ ^ (-(2 : ℝ))) (C := 1) (α := 2) (r := R)
      (by rw [RieszChaos.Geometry.finrank_pos_eq_three]; norm_num)
      (by rw [RieszChaos.Geometry.finrank_pos_eq_three]; norm_num) ?_ ?_
    · exact Filter.Eventually.of_forall fun y => by
        rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _)]
    · exact (measurable_norm.pow_const (-(2 : ℝ))).aestronglyMeasurable
  have hnn : 0 ≤ᵐ[volume.restrict (Metric.ball (0 : Pos) R)] fun y : Pos => ‖y‖ ^ (-(2 : ℝ)) :=
    ae_of_all _ fun y => Real.rpow_nonneg (norm_nonneg y) _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, Geometry.integral_ball_rpow_norm (by norm_num) (by norm_num) hR]
  congr 1
  norm_num

/-- Pointwise bound of the truncated potential by the radial kernel on its support. -/
lemma mxe_m1_abs_Y_le {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    (_hrτ : r ≤ τ) (y : Pos) : |Y χ τ r y| ≤ ‖y‖⁻¹ := by
  unfold Y
  rcases eq_or_ne ‖y‖ 0 with hy | hy
  · simp [hy]
  have hpos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy)
  have ha0 : 0 ≤ ‖y‖ / τ := div_nonneg hpos.le hτ.le
  have hb0 : 0 ≤ ‖y‖ / r := div_nonneg hpos.le hr.le
  have h1 : |χ (‖y‖ / τ) - χ (‖y‖ / r)| ≤ 1 := by
    have a1 := mxe_chi_nonneg hχ ha0
    have a2 := mxe_chi_le_one hχ ha0
    have b1 := mxe_chi_nonneg hχ hb0
    have b2 := mxe_chi_le_one hχ hb0
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  rw [abs_div, abs_norm, div_eq_mul_inv, ← one_div, one_div]
  calc |χ (‖y‖ / τ) - χ (‖y‖ / r)| * ‖y‖⁻¹ ≤ 1 * ‖y‖⁻¹ :=
        mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 hpos.le)
    _ = ‖y‖⁻¹ := one_mul _

/-- The squared truncated potential is dominated by the radial kernel on the ball of radius `2τ`. -/
lemma mxe_m1_Y_sq_le {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    (hrτ : r ≤ τ) (y : Pos) :
    ENNReal.ofReal (Y χ τ r y ^ 2) ≤
      (Metric.ball (0 : Pos) (2 * τ)).indicator (fun y => ENNReal.ofReal (‖y‖ ^ (-(2 : ℝ)))) y := by
  by_cases hy : ‖y‖ < 2 * τ
  · rw [Set.indicator_of_mem (show y ∈ Metric.ball (0 : Pos) (2 * τ) from by
      rw [mem_ball_zero_iff]; exact hy)]
    apply ENNReal.ofReal_le_ofReal
    have hab := mxe_m1_abs_Y_le hχ hτ hr hrτ y
    have hsq : Y χ τ r y ^ 2 ≤ (‖y‖⁻¹) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hab 2
    have e : ‖y‖ ^ (-(2 : ℝ)) = ‖y‖⁻¹ ^ 2 := by
      rw [Real.rpow_neg (norm_nonneg y), Real.rpow_two, inv_pow]
    rw [e]
    exact hsq
  · rw [Set.indicator_of_notMem (show y ∉ Metric.ball (0 : Pos) (2 * τ) from by
      rw [mem_ball_zero_iff]; exact hy)]
    have hY : Y χ τ r y = 0 := mxe_Y_eq_zero_of_le hχ hτ hr hrτ (by linarith [not_lt.1 hy])
    rw [hY]
    simp

/-- The lower integral of the squared truncated potential over the velocity-free position
variable, with the density majorant: `∫ Y(x - x')² dx'` is bounded uniformly in `x`. -/
lemma mxe_m1_Y_lintegral {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    (hrτ : r ≤ τ) (x : Pos) :
    ∫⁻ y : Pos, ENNReal.ofReal (Y χ τ r (x - y) ^ 2) ≤ ENNReal.ofReal (4 * Real.pi * (2 * τ)) := by
  rw [lintegral_sub_left_eq_self (fun y : Pos => ENNReal.ofReal (Y χ τ r y ^ 2)) x]
  refine (lintegral_mono (mxe_m1_Y_sq_le hχ hτ hr hrτ)).trans ?_
  rw [lintegral_indicator measurableSet_ball, mxe_m1_ball_lintegral (by linarith)]

end RieszChaos.ProofsB.Mxw
