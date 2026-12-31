module

public import RieszChaos.ProofsB.MaxwellLayer.MxeC

/-! # Differentiation of integrals within an interval, and facts on the gradient of `Y`

The within-interval form of differentiation under the integral sign: the derivative of
`t ↦ ∫ g t z dμ` within a convex set exists when the integrands are differentiable within the set
and their derivatives are dominated uniformly on the set. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos

namespace ProofsB.Mxw

/-- Differentiation under the integral sign within a convex set of times. -/
theorem mxe_hasDerivWithinAt_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {I : Set ℝ} (hI : Convex ℝ I) {g g' : ℝ → α → ℝ} {s : ℝ} (hs : s ∈ I)
    (hint : ∀ t ∈ I, Integrable (g t) μ)
    (hd : ∀ z : α, ∀ t ∈ I, HasDerivWithinAt (fun u => g u z) (g' t z) I t)
    (hmeas' : ∀ t ∈ I, AEStronglyMeasurable (g' t) μ)
    (B : α → ℝ) (hB : Integrable B μ) (hbound : ∀ t ∈ I, ∀ z : α, ‖g' t z‖ ≤ B z) :
    HasDerivWithinAt (fun u => ∫ z, g u z ∂μ) (∫ z, g' s z ∂μ) I s := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have key : Tendsto (fun t => ∫ z, slope (fun u => g u z) s t ∂μ) (𝓝[I \ {s}] s)
      (𝓝 (∫ z, g' s z ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hB ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [slope_def_module]
      exact ((hint t ht.1).aestronglyMeasurable.sub (hint s hs).aestronglyMeasurable).const_smul ((t - s)⁻¹ : ℝ)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      refine Filter.Eventually.of_forall fun z => ?_
      have hB0 : 0 ≤ B z := le_trans (norm_nonneg _) (hbound s hs z)
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u hu => hd z u hu) (fun u hu => hbound u hu z) hI hs ht.1
      have hne : ‖t - s‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr ht.2)
      rw [slope_def_module, norm_smul, norm_inv]
      have hpos : 0 < ‖t - s‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      calc ‖t - s‖⁻¹ * ‖g t z - g s z‖ ≤ ‖t - s‖⁻¹ * (B z * ‖t - s‖) :=
            mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr hpos.le)
        _ = B z := by field_simp
    · filter_upwards with z
      exact hasDerivWithinAt_iff_tendsto_slope.1 (hd z s hs)
  have hcongr : (fun t => slope (fun u => ∫ z, g u z ∂μ) s t) =ᶠ[𝓝[I \ {s}] s]
      fun t => ∫ z, slope (fun u => g u z) s t ∂μ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [slope_def_module]
    rw [integral_smul, integral_sub (hint t ht.1) (hint s hs)]
  exact key.congr' hcongr.symm

/-- The gradient of a function with bounded support: the derivative of `Y` is bounded. -/
theorem mxe_fderiv_Y_bound {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    (hrτ : r ≤ τ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Pos, ‖fderiv ℝ (Y χ τ r) y‖ ≤ C := by
  have hC1 := mxe_Y_contDiff hχ hτ hr hrτ
  have hcont : Continuous (fderiv ℝ (Y χ τ r)) := hC1.continuous_fderiv (by norm_num)
  obtain ⟨C0, hC0⟩ := (isCompact_closedBall (0 : Pos) (2 * τ)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max C0 0, le_max_right _ _, fun y => ?_⟩
  by_cases hy : ‖y‖ ≤ 2 * τ
  · exact (hC0 y (by simpa [Metric.mem_closedBall, dist_zero_right] using hy)).trans (le_max_left _ _)
  · push_neg at hy
    have hev : Y χ τ r =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [IsOpen.mem_nhds (isOpen_lt continuous_const continuous_norm) hy] with z hz
      exact mxe_Y_eq_zero_of_le hχ hτ hr hrτ (le_of_lt (show 2 * τ < ‖z‖ from hz))
    rw [hev.fderiv_eq]
    simp

/-- The gradient of `Y` is bounded. -/
theorem mxe_gradient_Y_bound {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    (hrτ : r ≤ τ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Pos, ‖gradient (Y χ τ r) y‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := mxe_fderiv_Y_bound hχ hτ hr hrτ
  refine ⟨C, hC, fun y => ?_⟩
  unfold gradient
  rw [LinearIsometryEquiv.norm_map]
  exact hb y

/-- The gradient of the even function `Y` is odd. -/
theorem mxe_gradient_Y_odd {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    (hrτ : r ≤ τ) (y : Pos) : gradient (Y χ τ r) (-y) = -gradient (Y χ τ r) y := by
  have hC1 := mxe_Y_contDiff hχ hτ hr hrτ
  have hdiff : Differentiable ℝ (Y χ τ r) := hC1.differentiable (by norm_num)
  have hfun : (Y χ τ r ∘ fun z : Pos => -z) = Y χ τ r := funext fun z => mxe_Y_even χ τ r z
  have hneg : HasFDerivAt (fun z : Pos => -z) (-ContinuousLinearMap.id ℝ Pos) y :=
    (hasFDerivAt_id y).neg
  have hc := (hdiff (-y)).hasFDerivAt.comp y hneg
  rw [hfun] at hc
  have huniq := hc.unique (hdiff y).hasFDerivAt
  have hlin : fderiv ℝ (Y χ τ r) (-y) = -fderiv ℝ (Y χ τ r) y := by
    ext v
    have h := congrArg (fun L => L v) huniq
    simp at h ⊢
    linarith
  unfold gradient
  rw [hlin, map_neg]

end ProofsB.Mxw
end RieszChaos
