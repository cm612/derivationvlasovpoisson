module

public import VPFPChaos.Tracking.H4.Close.WG1
public import VPFPChaos.Tracking.H4.Close.Defs

/-!
# H4 weight: the regularised defect `g_R` and its force `A_R`

`g_R = η g_a` with the smooth radial cut-off `η`. We prove: `g_R` is smooth, compactly supported
(it vanishes for `‖x‖ ≥ a`), nonnegative, even; its gradient is odd; `A_R = -∇g_R` is bounded and
Lipschitz.

Main declarations: `trkH4w_gR_contDiff`, `trkH4w_gR_hasCompactSupport`, `trkH4w_gR_nonneg`,
`trkH4w_gR_even`, `trkH4w_gradient_neg`, `trkH4w_AR_bdd_lip`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open CoulombCutoff MeasureTheory Set
open VPFPChaos.Tracking.Interface

lemma trkH4w_rho_pos {N : ℕ} (hN : 2 ≤ N) : 0 < trkH4c_rho N := by
  unfold trkH4c_rho
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have := Real.rpow_pos_of_pos hN0 (-4)
  positivity

lemma trkH4w_a_pos {N : ℕ} (hN : 2 ≤ N) : 0 < trkH4_a N :=
  VPFPChaos.Tracking.Support.trkSupport_trkH4_a_pos (by omega)

/-- The cut-off `η` is smooth. -/
lemma trkH4w_eta_contDiff (ρ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (trkH4c_eta ρ) := by
  unfold trkH4c_eta
  exact Real.smoothTransition.contDiff.comp
    (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)

/-- The cut-off vanishes for `‖x‖ ≤ ρ/2`. -/
lemma trkH4w_eta_zero {ρ : ℝ} (hρ : 0 < ρ) {x : Pos} (hx : ‖x‖ ≤ ρ / 2) :
    trkH4c_eta ρ x = 0 := by
  unfold trkH4c_eta
  apply Real.smoothTransition.zero_of_nonpos
  apply div_nonpos_of_nonpos_of_nonneg
  · nlinarith [norm_nonneg x]
  · nlinarith

lemma trkH4w_eta_nonneg (ρ : ℝ) (x : Pos) : 0 ≤ trkH4c_eta ρ x :=
  Real.smoothTransition.nonneg _

lemma trkH4w_eta_neg (ρ : ℝ) (x : Pos) : trkH4c_eta ρ (-x) = trkH4c_eta ρ x := by
  unfold trkH4c_eta
  rw [norm_neg]

/-- `g_R` is smooth. -/
lemma trkH4w_gR_contDiff {φ : Pos → ℝ} (hφ : trkH4_Mollifier φ) {N : ℕ} (hN : 2 ≤ N) :
    ContDiff ℝ (⊤ : ℕ∞) (trkH4c_gR φ N) := by
  have hρ := trkH4w_rho_pos hN
  have ha := trkH4w_a_pos hN
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    have hev : trkH4c_gR φ N =ᶠ[nhds (0 : Pos)] fun _ => (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds (0 : Pos) (half_pos hρ)] with y hy
      rw [mem_ball_zero_iff] at hy
      unfold trkH4c_gR
      rw [trkH4w_eta_zero hρ hy.le, zero_mul]
    exact (contDiffAt_const).congr_of_eventuallyEq hev
  · unfold trkH4c_gR
    exact ((trkH4w_eta_contDiff (trkH4c_rho N)).contDiffAt).mul (trkH4w_g_contDiffAt hφ ha hx)

/-- `g_R` vanishes for `‖x‖ ≥ a`. -/
lemma trkH4w_gR_zero_outside {φ : Pos → ℝ} (hφ : trkH4_Mollifier φ) {N : ℕ} (hN : 2 ≤ N)
    {x : Pos} (hx : trkH4_a N ≤ ‖x‖) : trkH4c_gR φ N x = 0 := by
  unfold trkH4c_gR
  rw [trkH4w_g_zero_outside hφ (trkH4w_a_pos hN) hx, mul_zero]

/-- `g_R` has compact support. -/
lemma trkH4w_gR_hasCompactSupport {φ : Pos → ℝ} (hφ : trkH4_Mollifier φ) {N : ℕ} (hN : 2 ≤ N) :
    HasCompactSupport (trkH4c_gR φ N) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Pos) (trkH4_a N)) fun x hx => ?_
  apply trkH4w_gR_zero_outside hφ hN
  rw [mem_closedBall_zero_iff] at hx
  exact (not_le.mp hx).le

/-- `g_R` is nonnegative. -/
lemma trkH4w_gR_nonneg {φ : Pos → ℝ} (hφ : trkH4_Mollifier φ) {N : ℕ} (hN : 2 ≤ N) (x : Pos) :
    0 ≤ trkH4c_gR φ N x := by
  unfold trkH4c_gR
  by_cases hx : x = 0
  · rw [hx, trkH4w_eta_zero (trkH4w_rho_pos hN)
      (by rw [norm_zero]; exact (half_pos (trkH4w_rho_pos hN)).le), zero_mul]
  · exact mul_nonneg (trkH4w_eta_nonneg _ _)
      (VPFPChaos.Tracking.Support.trkSupport_trkH4_g_nonneg hφ (trkH4w_a_pos hN) x hx)

/-- `g_R` is even. -/
lemma trkH4w_gR_even {φ : Pos → ℝ} (hφ : trkH4_Mollifier φ) {N : ℕ} (hN : 2 ≤ N) (x : Pos) :
    trkH4c_gR φ N (-x) = trkH4c_gR φ N x := by
  unfold trkH4c_gR
  rw [trkH4w_eta_neg]
  by_cases hx : x = 0
  · rw [hx, neg_zero]
  · rw [VPFPChaos.Tracking.H4.trkH4_g_neg hφ (trkH4w_a_pos hN) hx]

/-- The gradient of an even differentiable function is odd. -/
lemma trkH4w_gradient_neg {f : Pos → ℝ} (hd : Differentiable ℝ f)
    (he : ∀ y, f (-y) = f y) (x : Pos) :
    gradient f (-x) = -gradient f x := by
  have hcomp : fderiv ℝ f x = (fderiv ℝ f (-x)).comp (-ContinuousLinearMap.id ℝ Pos) := by
    have h1 : HasFDerivAt f (fderiv ℝ f x) x := (hd x).hasFDerivAt
    have hneg : HasFDerivAt (fun y : Pos => -y) (-ContinuousLinearMap.id ℝ Pos) x :=
      (hasFDerivAt_id x).neg
    have h2 := HasFDerivAt.comp x (hd (-x)).hasFDerivAt hneg
    have hfe : (f ∘ fun y => -y) = f := funext fun y => he y
    rw [hfe] at h2
    exact h1.unique h2
  refine ext_inner_right ℝ fun v => ?_
  rw [inner_gradient_left, inner_neg_left, inner_gradient_left, hcomp]
  simp

/-- The gradient of a smooth function is `C¹`. -/
lemma trkH4w_gradient_contDiff {f : Pos → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ 1 (gradient f) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by simp)
  exact (InnerProductSpace.toDual ℝ Pos).symm.contDiff.comp h1

/-- Compact support of the gradient of a compactly supported function. -/
lemma trkH4w_gradient_hasCompactSupport {f : Pos → ℝ} (hc : HasCompactSupport f) :
    HasCompactSupport (gradient f) :=
  (hc.fderiv (𝕜 := ℝ)).comp_left (map_zero (InnerProductSpace.toDual ℝ Pos).symm)

/-- A `C¹` map with compact support is bounded and Lipschitz. -/
lemma trkH4w_cs_bdd_lip {F : Pos → Pos} (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) :
    (∃ M : ℝ, ∀ x, ‖F x‖ ≤ M) ∧ ∃ L : NNReal, LipschitzWith L F := by
  refine ⟨hF.continuous.bounded_above_of_compact_support hc, ?_⟩
  have hcont : Continuous (fun x => fderiv ℝ F x) :=
    hF.continuous_fderiv (by norm_num)
  obtain ⟨M, hM⟩ := hcont.bounded_above_of_compact_support (hc.fderiv (𝕜 := ℝ))
  refine ⟨Real.toNNReal M, lipschitzWith_of_nnNorm_fderiv_le (𝕜 := ℝ) (hF.differentiable (by norm_num)) fun x => ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  exact (hM x).trans (Real.le_coe_toNNReal M)

/-- `A_R = -∇g_R` is bounded and Lipschitz. -/
lemma trkH4w_AR_bdd_lip {φ : Pos → ℝ} (hφ : trkH4_Mollifier φ) {N : ℕ} (hN : 2 ≤ N) :
    (∃ M : ℝ, ∀ x, ‖trkH4c_AR φ N x‖ ≤ M) ∧ ∃ L : NNReal, LipschitzWith L (trkH4c_AR φ N) := by
  have hgc := trkH4w_gR_contDiff hφ hN
  have hF : ContDiff ℝ 1 (trkH4c_AR φ N) := (trkH4w_gradient_contDiff hgc).neg
  have hFc : HasCompactSupport (trkH4c_AR φ N) :=
    (trkH4w_gradient_hasCompactSupport (trkH4w_gR_hasCompactSupport hφ hN)).neg
  exact trkH4w_cs_bdd_lip hF hFc

/-- The regularised force is odd. -/
lemma trkH4w_AR_neg {φ : Pos → ℝ} (hφ : trkH4_Mollifier φ) {N : ℕ} (hN : 2 ≤ N) (x : Pos) :
    trkH4c_AR φ N (-x) = -trkH4c_AR φ N x := by
  unfold trkH4c_AR
  have hd : Differentiable ℝ (trkH4c_gR φ N) :=
    (trkH4w_gR_contDiff hφ hN).differentiable (by simp)
  rw [trkH4w_gradient_neg hd (trkH4w_gR_even hφ hN) x, neg_neg]

end VPFPChaos.Tracking.H4.Close
