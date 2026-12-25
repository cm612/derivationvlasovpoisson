module

public import ChaosF.Final.Proofs.AdjOpA

/-! # ADJ-OP (B): the velocity current and integration by parts in `v`

`adj_Jvec g h y = ∫ v, g (y,v) • ∇_v h (y,v) dv` is `adj_testCurrent` with `f u = g`, `φ = h`.
For a fixed direction `e`, `⟪e, J(y)⟫ = ∫ g · ∂_e h` (when integrable), and by integration by parts
`= -∫ h · ∂_e g`. The bound below holds in both cases (integrable or not). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Topology RepulsiveChaos RepulsiveChaos.ExampleSplit
open scoped ContDiff

/-- The velocity current of `h` against the weight `g` at `y` (`testCurrent` with `φ = h`). -/
noncomputable def adj_Jvec (g h : Phase → ℝ) (y : Pos) : Pos :=
  ∫ v : Pos, g (y, v) • gradient (fun w : Pos => h (y, w)) v

theorem adj_inner_gradient (φ : Pos → ℝ) (v e : Pos) :
    inner ℝ e (gradient φ v) = fderiv ℝ φ v e := by
  unfold gradient
  rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]

/-- Derivative of a slice in the velocity variable. -/
theorem adj_fderiv_slice {h : Phase → ℝ} (hh : Differentiable ℝ h) (y v e : Pos) :
    fderiv ℝ (fun w : Pos => h (y, w)) v e = fderiv ℝ h (y, v) (0, e) := by
  have hc : HasFDerivAt (fun w : Pos => ((y, w) : Phase))
      ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos)) v :=
    (hasFDerivAt_const y v).prodMk (hasFDerivAt_id v)
  have hd : HasFDerivAt (fun w : Pos => h (y, w))
      ((fderiv ℝ h (y, v)).comp ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos))) v :=
    (hh (y, v)).hasFDerivAt.comp v hc
  rw [hd.fderiv]
  simp

/-- Integration by parts in the velocity variable, for a fixed slice. -/
theorem adj_ibp_slice {g h : Phase → ℝ} (hg : Differentiable ℝ g) (hh : Differentiable ℝ h) (y e : Pos)
    (h1 : Integrable (fun v : Pos => g (y, v) * fderiv ℝ (fun w : Pos => h (y, w)) v e))
    (h2 : Integrable (fun v : Pos => fderiv ℝ (fun w : Pos => g (y, w)) v e * h (y, v)))
    (h3 : Integrable (fun v : Pos => g (y, v) * h (y, v))) :
    ∫ v : Pos, g (y, v) * fderiv ℝ (fun w : Pos => h (y, w)) v e =
      -∫ v : Pos, fderiv ℝ (fun w : Pos => g (y, w)) v e * h (y, v) := by
  have hG : Differentiable ℝ (fun v : Pos => g (y, v)) := fun v =>
    (hg (y, v)).comp v (differentiableAt_const y |>.prodMk differentiableAt_id)
  have hH : Differentiable ℝ (fun v : Pos => h (y, v)) := fun v =>
    (hh (y, v)).comp v (differentiableAt_const y |>.prodMk differentiableAt_id)
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h2 h1 h3 (fun x _ => hG x) (fun x _ => hH x)

/-- **Pointwise bound of the velocity current.** For `g` with `|g| ≤ C e^{-c‖z‖}` and `|∇g| ≤ C e^{-c‖z‖}`, and
`h ∈ C¹` with `|h| ≤ M` (no bound on `∇h`), the component `⟪e, J(y)⟫` (`‖e‖ ≤ 1`) is bounded by
`C M (∫ e^{-c/2 ‖v‖}) e^{-c/2 ‖y‖}`. If `g·∇h` is not integrable, `J(y) = 0`. -/
theorem adj_op_inner_bound {g h : Phase → ℝ} {C c M : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h)
    (hg0 : ∀ z : Phase, ‖g z‖ ≤ C * expW c z) (hg1 : ∀ z : Phase, ‖fderiv ℝ g z‖ ≤ C * expW c z)
    (hhb : ∀ z : Phase, |h z| ≤ M) (y e : Pos) (he : ‖e‖ ≤ 1) :
    |inner ℝ e (adj_Jvec g h y)| ≤ C * M * ((∫ v : Pos, expW (c / 2) v) * expW (c / 2) y) := by
  have hc2 : 0 < c / 2 := by linarith
  have hI0 : 0 ≤ ∫ v : Pos, expW (c / 2) v := integral_nonneg fun v => expW_nonneg _ _
  have hy0 : 0 ≤ expW (c / 2) y := expW_nonneg _ _
  have hRHS : 0 ≤ C * M * ((∫ v : Pos, expW (c / 2) v) * expW (c / 2) y) :=
    mul_nonneg (mul_nonneg hC hM) (mul_nonneg hI0 hy0)
  have hw : ‖((0 : Pos), e)‖ ≤ 1 := by
    rw [Prod.norm_def]
    exact max_le (by simp) he
  have hDG : ∀ v : Pos, |fderiv ℝ (fun w : Pos => g (y, w)) v e| ≤ C * expW c ((y, v) : Phase) := by
    intro v
    rw [adj_fderiv_slice (hg.differentiable (by norm_num)) y v e, ← Real.norm_eq_abs]
    calc ‖fderiv ℝ g (y, v) (0, e)‖ ≤ ‖fderiv ℝ g (y, v)‖ * ‖((0 : Pos), e)‖ :=
          (fderiv ℝ g (y, v)).le_opNorm _
      _ ≤ (C * expW c ((y, v) : Phase)) * 1 :=
          mul_le_mul (hg1 _) hw (norm_nonneg _) (mul_nonneg hC (expW_nonneg _ _))
      _ = C * expW c ((y, v) : Phase) := mul_one _
  have hGc : Continuous (fun v : Pos => g (y, v)) :=
    hg.continuous.comp (continuous_const.prodMk continuous_id)
  have hHc : Continuous (fun v : Pos => h (y, v)) :=
    hh.continuous.comp (continuous_const.prodMk continuous_id)
  have hDc : Continuous (fun v : Pos => fderiv ℝ (fun w : Pos => g (y, w)) v e) := by
    have : (fun v : Pos => fderiv ℝ (fun w : Pos => g (y, w)) v e) =
        fun v => fderiv ℝ g (y, v) (0, e) :=
      funext fun v => adj_fderiv_slice (hg.differentiable (by norm_num)) y v e
    rw [this]
    exact ((hg.continuous_fderiv (by norm_num)).comp (continuous_const.prodMk continuous_id)).clm_apply
      continuous_const
  have hW : Integrable (fun v : Pos => C * M * expW c ((y, v) : Phase)) :=
    (expW_section_integrable hc y).const_mul (C * M)
  have hW' : Integrable (fun v : Pos => C * M * (expW (c / 2) y * expW (c / 2) v)) :=
    ((expW_integrable hc2).const_mul (expW (c / 2) y)).const_mul (C * M)
  have hpt : ∀ v : Pos, ‖g (y, v)‖ * M ≤ C * M * expW c ((y, v) : Phase) := fun v => by
    have := hg0 (y, v)
    nlinarith [expW_nonneg c ((y, v) : Phase)]
  have h3 : Integrable (fun v : Pos => g (y, v) * h (y, v)) := by
    refine Integrable.mono' hW (hGc.mul hHc).aestronglyMeasurable (ae_of_all _ fun v => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    calc ‖g (y, v)‖ * |h (y, v)| ≤ ‖g (y, v)‖ * M := mul_le_mul_of_nonneg_left (hhb _) (norm_nonneg _)
      _ ≤ C * M * expW c ((y, v) : Phase) := hpt v
  have hDH : ∀ v : Pos, |fderiv ℝ (fun w : Pos => g (y, w)) v e * h (y, v)| ≤
      C * M * (expW (c / 2) y * expW (c / 2) v) := fun v => by
    rw [abs_mul]
    calc |fderiv ℝ (fun w : Pos => g (y, w)) v e| * |h (y, v)|
        ≤ (C * expW c ((y, v) : Phase)) * M :=
          mul_le_mul (hDG v) (hhb _) (abs_nonneg _) (mul_nonneg hC (expW_nonneg _ _))
      _ = C * M * expW c ((y, v) : Phase) := by ring
      _ ≤ C * M * (expW (c / 2) y * expW (c / 2) v) :=
          mul_le_mul_of_nonneg_left (adj_op_expW_split hc y v) (mul_nonneg hC hM)
  have h2 : Integrable (fun v : Pos => fderiv ℝ (fun w : Pos => g (y, w)) v e * h (y, v)) :=
    Integrable.mono' hW' (hDc.mul hHc).aestronglyMeasurable (ae_of_all _ fun v => by
      rw [Real.norm_eq_abs]; exact hDH v)
  by_cases hF : Integrable (fun v : Pos => g (y, v) • gradient (fun w : Pos => h (y, w)) v)
  · have key : ∀ v : Pos, inner ℝ e (g (y, v) • gradient (fun w : Pos => h (y, w)) v) =
        g (y, v) * fderiv ℝ (fun w : Pos => h (y, w)) v e := fun v => by
      rw [real_inner_smul_right, adj_inner_gradient]
    have hin : inner ℝ e (adj_Jvec g h y) =
        ∫ v : Pos, g (y, v) * fderiv ℝ (fun w : Pos => h (y, w)) v e := by
      unfold adj_Jvec
      rw [← integral_inner hF e]
      exact integral_congr_ae (ae_of_all _ key)
    have h1 : Integrable (fun v : Pos => g (y, v) * fderiv ℝ (fun w : Pos => h (y, w)) v e) := by
      refine (hF.inner_const e).congr (ae_of_all _ fun v => ?_)
      dsimp only
      rw [real_inner_comm]
      exact key v
    rw [hin, adj_ibp_slice (hg.differentiable (by norm_num)) (hh.differentiable (by norm_num)) y e h1 h2 h3,
      abs_neg]
    calc |∫ v : Pos, fderiv ℝ (fun w : Pos => g (y, w)) v e * h (y, v)|
        ≤ ∫ v : Pos, |fderiv ℝ (fun w : Pos => g (y, w)) v e * h (y, v)| := abs_integral_le_integral_abs
      _ ≤ ∫ v : Pos, C * M * (expW (c / 2) y * expW (c / 2) v) :=
          integral_mono h2.abs hW' hDH
      _ = C * M * ((∫ v : Pos, expW (c / 2) v) * expW (c / 2) y) := by
          simp only [integral_const_mul]
          ring
  · have h0 : adj_Jvec g h y = 0 := by
      unfold adj_Jvec
      exact integral_undef hF
    rw [h0, inner_zero_right, abs_zero]
    exact hRHS

end ChaosF.Proofs
