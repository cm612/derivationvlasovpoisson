module

public import RieszChaos.ProofsB.MaxwellLayer.MxkE3
public import RieszChaos.ProofsB.MaxwellLayer.MxkK1

/-! # Velocity kernel: measurability, pointwise bounds, linearity of the centred pair average -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw

lemma mxk_gradY_measurable (χ : ℝ → ℝ) (τ r : ℝ) : Measurable (gradient (Y χ τ r)) :=
  (InnerProductSpace.toDual ℝ Pos).symm.continuous.measurable.comp (measurable_fderiv ℝ (Y χ τ r))

lemma mxkL_measurable (χ : ℝ → ℝ) (τ r : ℝ) : Measurable (mxkL χ τ r) :=
  (RieszChaos.Geometry.measurable_rieszKernel_geometry 2).add (mxk_gradY_measurable χ τ r)

lemma mxkL1_measurable (χ : ℝ → ℝ) (τ r : ℝ) : Measurable (mxkL1 χ τ r) :=
  Measurable.ite (measurableSet_le measurable_norm measurable_const) (mxkL_measurable χ τ r)
    measurable_const

lemma mxkL2_measurable (χ : ℝ → ℝ) (τ r : ℝ) : Measurable (mxkL2 χ τ r) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_norm) (mxkL_measurable χ τ r)
    measurable_const

lemma mxkP1_measurable (χ : ℝ → ℝ) (τ r : ℝ) : Measurable (Function.uncurry (mxkP1 χ τ r)) := by
  have hA : Measurable (fun p : Phase × Phase => p.1.2 - p.2.2) := by fun_prop
  have hB : Measurable (fun p : Phase × Phase => mxkL1 χ τ r (p.1.1 - p.2.1)) := by
    exact (mxkL1_measurable χ τ r).comp (by fun_prop)
  exact (continuous_inner.measurable.comp (hA.prodMk hB))

lemma mxkP2_measurable (χ : ℝ → ℝ) (τ r : ℝ) : Measurable (Function.uncurry (mxkP2 χ τ r)) := by
  have hA : Measurable (fun p : Phase × Phase => p.1.2 - p.2.2) := by fun_prop
  have hB : Measurable (fun p : Phase × Phase => mxkL2 χ τ r (p.1.1 - p.2.1)) := by
    exact (mxkL2_measurable χ τ r).comp (by fun_prop)
  exact (continuous_inner.measurable.comp (hA.prodMk hB))

lemma mxk_L_split (χ : ℝ → ℝ) (τ r : ℝ) (y : Pos) : mxkL1 χ τ r y + mxkL2 χ τ r y = mxkL χ τ r y := by
  unfold mxkL1 mxkL2
  by_cases h : ‖y‖ ≤ 2 * r
  · have h' : ¬ 2 * r < ‖y‖ := not_lt.mpr h
    rw [if_pos h, if_neg h', add_zero]
  · have h' : 2 * r < ‖y‖ := lt_of_not_ge h
    rw [if_neg h, if_pos h', zero_add]

lemma mxk_ker_velocity_split (χ : ℝ → ℝ) (τ r : ℝ) (z w : Phase) :
    ker (fun z : Phase => velocity z) (mxkL χ τ r) z w = mxkP1 χ τ r z w + mxkP2 χ τ r z w := by
  unfold ker mxkP1 mxkP2
  rw [← inner_add_right, mxk_L_split]
  rfl

lemma mxk_vel_diff_le (z w : Phase) : ‖z.2 - w.2‖ ≤ (1 + ‖z.2‖) * (1 + ‖w.2‖) := by
  have h1 := norm_sub_le z.2 w.2
  nlinarith [norm_nonneg z.2, norm_nonneg w.2]

lemma mxkKS_nonneg (r : ℝ) (u : Pos) : 0 ≤ mxkKS r u := by
  unfold mxkKS
  exact Set.indicator_nonneg (fun u _ => by positivity) u

lemma mxkP1_norm_le {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {CL : ℝ} (hCL0 : 0 ≤ CL)
    (hCL : ∀ (τ r : ℝ), 0 < r → 2 * r ≤ τ → ∀ y : Pos,
      ‖rieszKernel 2 y + gradient (Y χ τ r) y‖ ≤ CL * ‖y‖ ^ (-(2 : ℝ)))
    {τ r : ℝ} (hr : 0 < r) (h2r : 2 * r ≤ τ) (z w : Phase) :
    |mxkP1 χ τ r z w| ≤ CL * ((1 + ‖z.2‖) * (1 + ‖w.2‖)) * mxkKS r (z.1 - w.1) := by
  unfold mxkP1
  have h1 := abs_real_inner_le_norm (z.2 - w.2) (mxkL1 χ τ r (z.1 - w.1))
  have hb := mxkL1_norm_le hχ hCL hr h2r (z.1 - w.1)
  have ha := mxk_vel_diff_le z w
  have hK := mxkKS_nonneg r (z.1 - w.1)
  calc |⟪z.2 - w.2, mxkL1 χ τ r (z.1 - w.1)⟫_ℝ|
      ≤ ‖z.2 - w.2‖ * ‖mxkL1 χ τ r (z.1 - w.1)‖ := h1
    _ ≤ ((1 + ‖z.2‖) * (1 + ‖w.2‖)) * (CL * mxkKS r (z.1 - w.1)) :=
        mul_le_mul ha hb (norm_nonneg _) (by positivity)
    _ = CL * ((1 + ‖z.2‖) * (1 + ‖w.2‖)) * mxkKS r (z.1 - w.1) := by ring

lemma mxkP2_sq_le {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {CL : ℝ} (hCL0 : 0 ≤ CL)
    (hCL : ∀ (τ r : ℝ), 0 < r → 2 * r ≤ τ → ∀ y : Pos,
      ‖rieszKernel 2 y + gradient (Y χ τ r) y‖ ≤ CL * ‖y‖ ^ (-(2 : ℝ)))
    {τ r : ℝ} (hr : 0 < r) (h2r : 2 * r ≤ τ) (z w : Phase) :
    mxkP2 χ τ r z w ^ 2 ≤ CL ^ 2 * ((1 + ‖z.2‖) ^ 2 * (1 + ‖w.2‖) ^ 2) * mxkKL τ (z.1 - w.1) := by
  unfold mxkP2
  have h1 := abs_real_inner_le_norm (z.2 - w.2) (mxkL2 χ τ r (z.1 - w.1))
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs, mul_pow] at hsq
  have ha := pow_le_pow_left₀ (norm_nonneg _) (mxk_vel_diff_le z w) 2
  have hb := mxkL2_norm_sq_le hχ hCL hCL0 hr h2r (z.1 - w.1)
  calc ⟪z.2 - w.2, mxkL2 χ τ r (z.1 - w.1)⟫_ℝ ^ 2
      ≤ ‖z.2 - w.2‖ ^ 2 * ‖mxkL2 χ τ r (z.1 - w.1)‖ ^ 2 := hsq
    _ ≤ ((1 + ‖z.2‖) * (1 + ‖w.2‖)) ^ 2 * (CL ^ 2 * mxkKL τ (z.1 - w.1)) :=
        mul_le_mul ha hb (by positivity) (by positivity)
    _ = CL ^ 2 * ((1 + ‖z.2‖) ^ 2 * (1 + ‖w.2‖) ^ 2) * mxkKL τ (z.1 - w.1) := by ring

/-- Linearity of the separately centred kernel in the kernel argument. -/
lemma mxk_sep_add {μ : Measure Phase} [IsProbabilityMeasure μ] {P1 P2 : Phase → Phase → ℝ}
    (h1 : Integrable (Function.uncurry P1) (μ.prod μ))
    (h2 : Integrable (Function.uncurry P2) (μ.prod μ))
    (r1 : ∀ z, Integrable (fun w => P1 z w) μ) (r2 : ∀ z, Integrable (fun w => P2 z w) μ)
    (c1 : ∀ z', Integrable (fun w => P1 w z') μ) (c2 : ∀ z', Integrable (fun w => P2 w z') μ)
    (z z' : Phase) :
    separatelyCentredKernel μ (fun a b => P1 a b + P2 a b) z z' =
      separatelyCentredKernel μ P1 z z' + separatelyCentredKernel μ P2 z z' := by
  have hR : mxkRow μ (fun a b => P1 a b + P2 a b) = fun u => mxkRow μ P1 u + mxkRow μ P2 u :=
    funext fun u => integral_add (r1 u) (r2 u)
  have hC : mxkCol μ (fun a b => P1 a b + P2 a b) = fun u => mxkCol μ P1 u + mxkCol μ P2 u :=
    funext fun u => integral_add (c1 u) (c2 u)
  have hM : mxkMean μ (fun a b => P1 a b + P2 a b) = mxkMean μ P1 + mxkMean μ P2 := by
    unfold mxkMean
    rw [hR]
    exact integral_add (mxk_row_integrable h1) (mxk_row_integrable h2)
  simp only [mxk_sep_eq, hR, hC, hM, Pi.add_apply]
  ring

lemma mxk_pairAvg_add {N : ℕ} (P1 P2 : Phase → Phase → ℝ) (Z : Config N) :
    pairKernelAverage (fun a b => P1 a b + P2 a b) Z =
      pairKernelAverage P1 Z + pairKernelAverage P2 Z := by
  unfold pairKernelAverage
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

end RieszChaos.ProofsB.Mxw
