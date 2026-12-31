module

public import VPFPChaos.Tracking.A2.KernelHormander
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# A2: Lipschitz bound for the smoothed kernel on the scale of the mollifier

On the ball of radius `8a`, `DK_a` has Lipschitz constant `C a⁻⁴`, uniformly in `a`.
This is obtained from the scaling `DK_a(x) = a⁻³ DK_1(x/a)` and compactness of `ℝ³`.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A2

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology Pointwise
open VPFPChaos.Tracking.Interface

/-- Uniform local Lipschitz bound for `DK_a` on the ball of radius `8a`. -/
lemma trkA2_DKernelCLM_lipschitz_small {φ : Pos → ℝ} (hφ : Interface.trkA2_Mollifier φ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (a : ℝ), 0 < a → ∀ (w w' : Pos),
      ‖w‖ ≤ 8 * a → ‖w'‖ ≤ 8 * a →
      ‖trkA2_DKernelCLM φ a w - trkA2_DKernelCLM φ a w'‖ ≤
        L * a ^ (-(4 : ℝ)) * ‖w' - w‖ := by
  let K1 : Pos → Pos := trkA2_K φ 1
  have hK1 : ContDiff ℝ (⊤ : ℕ∞) K1 := trkA2_K_contDiff hφ one_pos
  have hD : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ K1) := by
    simpa using hK1.fderiv_right (m := (⊤ : ℕ∞))
  obtain ⟨K, hK⟩ := hD.contDiffOn.exists_lipschitzOnWith (n := (⊤ : ℕ∞)) (by simp)
    (convex_closedBall (0 : Pos) 8) (isCompact_closedBall (0 : Pos) 8)
  let L : ℝ := max (K : ℝ) 0
  have hL0 : 0 ≤ L := le_max_right _ _
  refine ⟨L, hL0, fun a ha w w' hw hw' => ?_⟩
  have hscale_w := trkA2_DKernelCLM_scale hφ ha w
  have hscale_w' := trkA2_DKernelCLM_scale hφ ha w'
  have hwa : a⁻¹ • w ∈ closedBall (0 : Pos) 8 := by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ha)]
    calc a⁻¹ * ‖w‖ ≤ a⁻¹ * (8 * a) := mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr ha.le)
      _ = 8 := by field_simp [ha.ne']
  have hwa' : a⁻¹ • w' ∈ closedBall (0 : Pos) 8 := by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ha)]
    calc a⁻¹ * ‖w'‖ ≤ a⁻¹ * (8 * a) := mul_le_mul_of_nonneg_left hw' (inv_nonneg.mpr ha.le)
      _ = 8 := by field_simp [ha.ne']
  have hDdiff : ‖fderiv ℝ K1 (a⁻¹ • w) - fderiv ℝ K1 (a⁻¹ • w')‖ ≤
      L * ‖a⁻¹ • w - a⁻¹ • w'‖ := by
    have h := hK.dist_le_mul (a⁻¹ • w) hwa (a⁻¹ • w') hwa'
    rw [dist_eq_norm, dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hsub : trkA2_DKernelCLM φ a w - trkA2_DKernelCLM φ a w' =
      (a ^ 3)⁻¹ • (trkA2_DKernelCLM φ 1 (a⁻¹ • w) -
        trkA2_DKernelCLM φ 1 (a⁻¹ • w')) := by
    rw [hscale_w, hscale_w', smul_sub]
  have hnorm : ‖trkA2_DKernelCLM φ a w - trkA2_DKernelCLM φ a w'‖ =
      (a ^ 3)⁻¹ * ‖trkA2_DKernelCLM φ 1 (a⁻¹ • w) -
        trkA2_DKernelCLM φ 1 (a⁻¹ • w')‖ := by
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hdiff_eq : a⁻¹ • w - a⁻¹ • w' = a⁻¹ • (w - w') := by
    rw [smul_sub]
  have hnorm2 : ‖a⁻¹ • w - a⁻¹ • w'‖ = a⁻¹ * ‖w - w'‖ := by
    rw [hdiff_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha),
      norm_sub_rev]
  have hpow4 : (a ^ 3)⁻¹ * a⁻¹ = a ^ (-(4 : ℝ)) := by
    rw [Real.rpow_neg ha.le]
    norm_num
    field_simp [ha.ne']
  calc ‖trkA2_DKernelCLM φ a w - trkA2_DKernelCLM φ a w'‖
      = (a ^ 3)⁻¹ * ‖trkA2_DKernelCLM φ 1 (a⁻¹ • w) -
          trkA2_DKernelCLM φ 1 (a⁻¹ • w')‖ := hnorm
    _ ≤ (a ^ 3)⁻¹ * (L * ‖a⁻¹ • w - a⁻¹ • w'‖) := by
        exact mul_le_mul_of_nonneg_left hDdiff (by positivity)
    _ = (a ^ 3)⁻¹ * (L * (a⁻¹ * ‖w - w'‖)) := by rw [hnorm2]
    _ = L * a ^ (-(4 : ℝ)) * ‖w' - w‖ := by
        rw [norm_sub_rev, ← hpow4]
        ring

end VPFPChaos.Tracking.A2
