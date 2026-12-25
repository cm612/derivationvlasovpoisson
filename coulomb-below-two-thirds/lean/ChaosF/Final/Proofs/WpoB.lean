module

public import ChaosF.Final.Proofs.WpoDefs

/-! # Job WPO, step W2 (first part): differentiation of the phase mollification `∫ ψ(z - y) η(y) dy`
under the integral, for a moving factor `ψ` with bounded derivative (the derivative falls on `ψ`, not on the kernel `η`;
Mathlib's `HasCompactSupport.hasFDerivAt_convolution_*` move it onto the compactly supported factor). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-- The phase mollification of `ψ` by the kernel `η`. -/
noncomputable def wpo_mol (ψ η : Phase → ℝ) (z : Phase) : ℝ :=
  ∫ y : Phase, ψ (z - y) * η y

/-- The integrand `z ↦ ψ(z - y) η(y)` of the mollification has derivative `η(y) • ∇ψ(z - y)`. -/
theorem wpo_hasFDerivAt_integrand {ψ : Phase → ℝ} (hψ : ContDiff ℝ 1 ψ) (η : Phase → ℝ) (y z : Phase) :
    HasFDerivAt (fun x : Phase => ψ (x - y) * η y) (η y • fderiv ℝ ψ (z - y)) z := by
  have h1 : HasFDerivAt (fun x : Phase => ψ (x - y)) (fderiv ℝ ψ (z - y)) z := by
    have h0 := (hψ.differentiable one_ne_zero (z - y)).hasFDerivAt
    have h3 := h0.comp z ((hasFDerivAt_id z).sub_const y)
    rw [ContinuousLinearMap.comp_id] at h3
    exact h3
  have h2 := h1.mul_const (η y)
  convert h2 using 1

/-- Derivative of the mollification of a `C^1` function with bounded derivative. -/
theorem wpo_hasFDerivAt_mol {ψ η : Phase → ℝ} {M : ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hd : ∀ z, ‖fderiv ℝ ψ z‖ ≤ M) (hη : Continuous η) (hηc : HasCompactSupport η) (z : Phase) :
    HasFDerivAt (wpo_mol ψ η) (∫ y : Phase, η y • fderiv ℝ ψ (z - y)) z := by
  have hψc : Continuous ψ := hψ.continuous
  have hfc : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv one_ne_zero
  have hint : ∀ w : Phase, Integrable (fun y : Phase => ψ (w - y) * η y) := fun w => by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (hψc.comp (continuous_const.sub continuous_id)).mul hη
    · exact hηc.mul_left
  have hbd : Integrable (fun y : Phase => M * ‖η y‖) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (hη.norm).const_mul M
    · exact hηc.norm.mul_left
  unfold wpo_mol
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ) (bound := fun y : Phase => M * ‖η y‖)
    (F := fun x y => ψ (x - y) * η y) (F' := fun x y => η y • fderiv ℝ ψ (x - y)) univ_mem
  · exact Eventually.of_forall fun w => (hint w).aestronglyMeasurable
  · exact (hint z)
  · exact (hη.smul (hfc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · refine Eventually.of_forall fun y x _ => ?_
    rw [norm_smul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hd _) (norm_nonneg _)
  · exact hbd
  · exact Eventually.of_forall fun y x _ => wpo_hasFDerivAt_integrand hψ η y x

end ChaosF.Proofs
