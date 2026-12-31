module

public import RieszChaos.ProofsB.MaxwellLayer.MxwDefs

/-! # The truncated potential `Y` and the velocity kernel `L = K + ∇Y`: pointwise facts -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos

namespace ProofsB.Mxw

/-- The truncated potential `Y` vanishes on the ball of radius `r`. -/
lemma mxk_Y_eq_zero {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {τ r : ℝ} (hr : 0 < r)
    (h2r : 2 * r ≤ τ) {y : Pos} (hy : ‖y‖ < r) : Y χ τ r y = 0 := by
  have hτ : 0 < τ := by linarith
  have h1 : ‖y‖ / τ ≤ 1 := by
    rw [div_le_one hτ]
    linarith
  have h2 : ‖y‖ / r ≤ 1 := by
    rw [div_le_one hr]
    exact hy.le
  unfold Y
  rw [hχ.eq_one _ (div_nonneg (norm_nonneg _) hτ.le) h1,
    hχ.eq_one _ (div_nonneg (norm_nonneg _) hr.le) h2]
  simp

/-- On the annulus `2 r ≤ ‖y‖ ≤ τ` the truncated potential is `1 / ‖y‖`. -/
lemma mxk_Y_eq_inv {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {τ r : ℝ} (hr : 0 < r)
    (h2r : 2 * r ≤ τ) {y : Pos} (hy1 : 2 * r ≤ ‖y‖) (hy2 : ‖y‖ ≤ τ) :
    Y χ τ r y = ‖y‖⁻¹ := by
  have hτ : 0 < τ := by linarith
  have h1 : ‖y‖ / τ ≤ 1 := by
    rw [div_le_one hτ]
    exact hy2
  have h2 : 2 ≤ ‖y‖ / r := by
    rw [le_div_iff₀ hr]
    linarith
  unfold Y
  rw [hχ.eq_one _ (div_nonneg (norm_nonneg _) hτ.le) h1, hχ.eq_zero _ h2]
  simp

/-- The truncated potential `Y` vanishes outside the ball of radius `2 τ`. -/
lemma mxk_Y_eq_zero_far {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {τ r : ℝ} (hr : 0 < r)
    (h2r : 2 * r ≤ τ) {y : Pos} (hy : 2 * τ ≤ ‖y‖) : Y χ τ r y = 0 := by
  have hτ : 0 < τ := by linarith
  have h1 : 2 ≤ ‖y‖ / τ := by
    rw [le_div_iff₀ hτ]
    linarith
  have h2 : 2 ≤ ‖y‖ / r := by
    rw [le_div_iff₀ hr]
    linarith
  unfold Y
  rw [hχ.eq_zero _ h1, hχ.eq_zero _ h2]
  simp

/-- The gradient of `z ↦ ‖z‖⁻¹` at `y ≠ 0` is `-‖y‖^(-3) • y`. -/
lemma mxk_hasGradient_inv_norm {y : Pos} (hy : y ≠ 0) :
    HasGradientAt (fun z : Pos => ‖z‖⁻¹) (-(‖y‖ ^ (-3 : ℝ)) • y) y := by
  have hy' : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hsq : HasFDerivAt (fun z : Pos => ‖z‖ ^ 2) (2 • innerSL ℝ y) y :=
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  have hsqrt := hsq.sqrt (pow_ne_zero 2 hy')
  have hfun : (fun z : Pos => Real.sqrt (‖z‖ ^ 2)) = fun z => ‖z‖ := by
    funext z
    exact Real.sqrt_sq (norm_nonneg z)
  rw [hfun] at hsqrt
  have hcomp : HasFDerivAt (fun z : Pos => ‖z‖⁻¹) _ y := (hasFDerivAt_inv hy').comp y hsqrt
  have hp : ‖y‖ ^ (-3 : ℝ) = (‖y‖ ^ 3)⁻¹ := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (norm_nonneg _),
      Real.rpow_natCast]
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hcomp using 1
  ext v
  rw [hp]
  simp [innerSL_apply_apply, Real.sqrt_sq (norm_nonneg y)]
  field_simp

/-- On the open annulus `2 r < ‖y‖ < τ` the velocity kernel `L = K + ∇Y` vanishes. -/
lemma mxk_L_eq_zero_annulus {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {τ r : ℝ} (hr : 0 < r)
    (h2r : 2 * r ≤ τ) {y : Pos} (hy1 : 2 * r < ‖y‖) (hy2 : ‖y‖ < τ) :
    rieszKernel 2 y + gradient (Y χ τ r) y = 0 := by
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, norm_zero] at hy1
    linarith
  have hev : Y χ τ r =ᶠ[𝓝 y] fun z : Pos => ‖z‖⁻¹ := by
    have hopen : ∀ᶠ z in 𝓝 y, 2 * r < ‖z‖ ∧ ‖z‖ < τ := by
      refine (IsOpen.mem_nhds ?_ ⟨hy1, hy2⟩)
      exact (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    filter_upwards [hopen] with z hz
    exact mxk_Y_eq_inv hχ hr h2r hz.1.le hz.2.le
  rw [hev.gradient_eq, (mxk_hasGradient_inv_norm hy0).gradient, rieszKernel_of_ne_zero 2 hy0]
  rw [show (-(1 + (2 : ℝ))) = (-3 : ℝ) by norm_num, neg_smul, add_neg_cancel]

end ProofsB.Mxw

end RieszChaos
