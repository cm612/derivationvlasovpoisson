module

public import RieszChaos.ProofsB.S5.ForceDeriv.S5ForceDerivUniform01
public import RieszChaos.ProofsB.SignCore.SgeForceLinear

/-! # Constants independent of the particle count and prediction radius
Adapted from the corresponding S5 force derivative estimates. -/
@[expose] public section
namespace RieszChaos.ProofsB
open Finset Filter MeasureTheory Set
open scoped Real Topology BigOperators ContDiff InnerProductSpace

lemma sge_predictionQL_iteratedFDeriv_clm_le (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {N : ℕ}, 1 ≤ N → ∀ {lval : ℝ}, 0 < lval → lval ≤ signH row N → ∀ W : Pos,
      ‖iteratedFDeriv ℝ m (predictionQL row N lval) W‖ ≤
        C * ((1 + ‖W‖ ^ 2)⁻¹ *
          (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) ^ (-((m : ℝ) / 2))) := by
  obtain ⟨C, hC0, hC⟩ :=
    sge_predictionQL_apply_iteratedFDeriv_le row hrow hd m
  refine ⟨C, hC0, ?_⟩
  intro N hN lval hl hlh W
  have hcd : ContDiffAt ℝ (m : WithTop ℕ∞) (predictionQL row N lval) W :=
    (contDiff_predictionQL row hrow hd hN hl hlh).contDiffAt.of_le
      (by exact_mod_cast le_top)
  have hfac0 : 0 ≤ (1 + ‖W‖ ^ 2)⁻¹ *
      (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) ^ (-((m : ℝ) / 2)) := by
    have h1 : 0 ≤ (1 + ‖W‖ ^ 2)⁻¹ := by positivity
    have h2 : 0 ≤ (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) ^ (-((m : ℝ) / 2)) :=
      Real.rpow_nonneg (by positivity) _
    exact mul_nonneg h1 h2
  have hCpos : 0 ≤ C * ((1 + ‖W‖ ^ 2)⁻¹ *
      (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) ^ (-((m : ℝ) / 2))) :=
    mul_nonneg hC0 hfac0
  refine norm_iteratedFDeriv_clm_le_of_apply hCpos hcd ?_
  intro K
  have h := hC hN hl hlh W K
  simpa [mul_assoc] using h

#print axioms sge_predictionQL_iteratedFDeriv_clm_le

end RieszChaos.ProofsB
