module

public import CoulombCutoff.Infra.Potential.LocalIntegrability

/-!
# Sup bound for `K ∗ ρ`

Infrastructure I3, node A.I3.2 (PLAN §3). Realises "splitting the field integral at radius one
gives bounded acceleration" (rev4 L279-295), i.e. `‖E‖∞ ≲ ‖ρ‖₁ + ‖ρ‖∞` (R4.2.1, E4).
Lean form with explicit constants and an arbitrary splitting radius `r > 0`:
`‖K ∗ ρ (x)‖ ≤ |ω| (4π r ‖ρ‖∞ + r⁻² ‖ρ‖₁)`; `r = 1` gives the printed estimate.

Main declarations: `integrable_kernelConv_integrand`, `norm_kernelConv_le`,
`norm_kernelConv_le_one`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Metric

/-- Auxiliary: the truncated kernel `‖K(x-·)‖ 1_{B(x,r)}` is integrable. -/
theorem aux_near_int (ω : ℝ) {r : ℝ} (hr : 0 < r) (x : Pos) :
    Integrable (fun y => ‖coulombKernel ω (x - y)‖ * (ball x r).indicator 1 y) := by
  have h := (integrable_indicator_iff (measurableSet_ball (x := (0:Pos)) (ε := r))).2
    (integrableOn_coulombKernel_ball ω hr).norm
  have := h.comp_sub_left x
  refine this.congr (Filter.Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ ball x r
  · have : x - y ∈ ball (0:Pos) r := by simpa [dist_eq_norm, norm_sub_rev] using hy
    simp [Set.indicator, hy, this]
  · have : x - y ∉ ball (0:Pos) r := by simpa [dist_eq_norm, norm_sub_rev] using hy
    simp [Set.indicator, hy, this]

/-- Auxiliary: `∫ ‖K(x-y)‖ 1_{B(x,r)}(y) dy = 4π|ω| r`. -/
theorem aux_near_integral (ω : ℝ) {r : ℝ} (hr : 0 < r) (x : Pos) :
    ∫ y, ‖coulombKernel ω (x - y)‖ * (ball x r).indicator 1 y = 4 * Real.pi * |ω| * r := by
  have h := integral_norm_coulombKernel_ball ω hr
  rw [← integral_indicator measurableSet_ball] at h
  rw [← h, ← integral_sub_left_eq_self _ (volume : Measure Pos) x]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ ball x r
  · have : x - y ∈ ball (0:Pos) r := by simpa [dist_eq_norm, norm_sub_rev] using hy
    simp [Set.indicator, hy, this]
  · have : x - y ∉ ball (0:Pos) r := by simpa [dist_eq_norm, norm_sub_rev] using hy
    simp [Set.indicator, hy, this]

/-- Auxiliary: pointwise near/far split of `‖ρ(y) K(x-y)‖`. -/
theorem aux_pointwise (ω : ℝ) {ρ : Pos → ℝ} {R : ℝ} (hR : ∀ x, |ρ x| ≤ R) {r : ℝ} (hr : 0 < r)
    (x y : Pos) :
    ‖ρ y • coulombKernel ω (x - y)‖ ≤
      R * (‖coulombKernel ω (x - y)‖ * (ball x r).indicator 1 y) +
        |ω| * (r ^ 2)⁻¹ * |ρ y| := by
  rw [norm_smul, Real.norm_eq_abs]
  by_cases hy : y ∈ ball x r
  · have h0 : 0 ≤ ‖coulombKernel ω (x - y)‖ := norm_nonneg _
    have : R * (‖coulombKernel ω (x - y)‖ * (ball x r).indicator 1 y) =
        R * ‖coulombKernel ω (x - y)‖ := by simp [hy]
    rw [this]
    have : 0 ≤ |ω| * (r ^ 2)⁻¹ * |ρ y| := by positivity
    nlinarith [hR y, mul_le_mul_of_nonneg_right (hR y) h0]
  · have h0 : ‖coulombKernel ω (x - y)‖ ≤ |ω| * (r ^ 2)⁻¹ := by
      rw [norm_coulombKernel_eq, Real.rpow_neg (norm_nonneg _), Real.rpow_two]
      have : r ≤ ‖x - y‖ := by
        simpa [dist_eq_norm, mem_ball, not_lt, norm_sub_rev] using hy
      gcongr
    have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR y)
    have : (ball x r).indicator (1 : Pos → ℝ) y = 0 := by simp [hy]
    rw [this]
    rw [mul_zero, mul_zero, zero_add]
    calc |ρ y| * ‖coulombKernel ω (x - y)‖ ≤ |ρ y| * (|ω| * (r ^ 2)⁻¹) := by gcongr
      _ = _ := by ring

/-- A.I3.2: for `ρ ∈ L¹ ∩ L^∞`, `y ↦ ρ(y) K(x - y)` is integrable. -/
theorem integrable_kernelConv_integrand (ω : ℝ) {ρ : Pos → ℝ} {R : ℝ} (hρ : Integrable ρ)
    (hR : ∀ x, |ρ x| ≤ R) (x : Pos) :
    Integrable (fun y => ρ y • coulombKernel ω (x - y)) := by
  have hr : (0:ℝ) < 1 := one_pos
  have hmeas : AEStronglyMeasurable (fun y => ρ y • coulombKernel ω (x - y)) volume := by
    refine hρ.aestronglyMeasurable.smul ?_
    unfold coulombKernel
    exact ((((measurable_norm.comp (measurable_const.sub measurable_id)).pow_const 3).inv.const_mul
      ω).smul (measurable_const.sub measurable_id)).aestronglyMeasurable
  refine Integrable.mono' (((aux_near_int ω hr x).const_mul R).add (hρ.norm.const_mul
    (|ω| * ((1:ℝ) ^ 2)⁻¹))) hmeas (Filter.Eventually.of_forall fun y => ?_)
  have := aux_pointwise ω hR hr x y
  simpa [mul_assoc] using this

/-- A.I3.2 (I3 sup bound): `‖K ∗ ρ (x)‖ ≤ |ω| (4π r R + r⁻² ‖ρ‖₁)` for every `r > 0`, where
`|ρ| ≤ R` and `‖ρ‖₁ = ∫ |ρ|`. -/
theorem norm_kernelConv_le (ω : ℝ) {ρ : Pos → ℝ} {R : ℝ} (hρ : Integrable ρ)
    (hR : ∀ x, |ρ x| ≤ R) {r : ℝ} (hr : 0 < r) (x : Pos) :
    ‖kernelConv ω ρ x‖ ≤ |ω| * (4 * Real.pi * r * R + (r ^ 2)⁻¹ * ∫ y, |ρ y|) := by
  have hi := integrable_kernelConv_integrand ω hρ hR x
  have hb : Integrable (fun y => R * (‖coulombKernel ω (x - y)‖ * (ball x r).indicator 1 y) +
        |ω| * (r ^ 2)⁻¹ * |ρ y|) :=
    ((aux_near_int ω hr x).const_mul R).add (hρ.norm.const_mul _)
  calc ‖kernelConv ω ρ x‖ ≤ ∫ y, ‖ρ y • coulombKernel ω (x - y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, (R * (‖coulombKernel ω (x - y)‖ * (ball x r).indicator 1 y) +
        |ω| * (r ^ 2)⁻¹ * |ρ y|) :=
      integral_mono hi.norm hb (fun y => aux_pointwise ω hR hr x y)
    _ = _ := by
      have hb2 : Integrable (fun y => |ω| * (r ^ 2)⁻¹ * |ρ y|) := hρ.norm.const_mul _
      rw [integral_add ((aux_near_int ω hr x).const_mul R) hb2,
        integral_const_mul, integral_const_mul, aux_near_integral ω hr x]
      ring

/-- A.I3.2: the printed form (`r = 1`): `‖K ∗ ρ‖∞ ≤ |ω| (4π ‖ρ‖∞ + ‖ρ‖₁)`. -/
theorem norm_kernelConv_le_one (ω : ℝ) {ρ : Pos → ℝ} {R : ℝ} (hρ : Integrable ρ)
    (hR : ∀ x, |ρ x| ≤ R) (x : Pos) :
    ‖kernelConv ω ρ x‖ ≤ |ω| * (4 * Real.pi * R + ∫ y, |ρ y|) := by
  simpa using norm_kernelConv_le ω hρ hR one_pos x

end CoulombCutoff
