module

public import ChaosF.Final.Proofs.AdjOpD

/-! # ADJ-OP (E): part (i) ingredients: the integrated-by-parts component and the Leibniz bound

For `h` with bounded derivatives `‖D^j h‖ ≤ M` (`j ≤ 4`), `⟪e, J_{h,u}(y)⟫ = ∫ (-h) · ∂_e g (y,·)` with `g = f u`.
The integrand `F_e = (-h) · ∂_e g` is `C⁴` with `‖D^j F_e‖ ≤ 30 M C_f e^{-c‖·‖}` for `j ≤ 4`, `‖e‖ ≤ 1`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Topology RepulsiveChaos RepulsiveChaos.ExampleSplit
open scoped ContDiff

/-- The weighted directional derivative `z ↦ -h z · ∂_e g z`. -/
noncomputable def adj_op_Fk (g h : Phase → ℝ) (e : Pos) : Phase → ℝ :=
  fun z => (-h z) * fderiv ℝ g z (0, e)

theorem adj_op_grad_bdd {h : Phase → ℝ} {M : ℝ} (hh : ContDiff ℝ 1 h) (hbh : ∀ z : Phase, ‖fderiv ℝ h z‖ ≤ M)
    (y v : Pos) : ‖gradient (fun w : Pos => h (y, w)) v‖ ≤ M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hbh (y, v))
  rw [gradient, LinearIsometryEquiv.norm_map]
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun e => ?_
  rw [adj_fderiv_slice (hh.differentiable (by norm_num)) y v e]
  have hw : ‖((0 : Pos), e)‖ = ‖e‖ := by simp [Prod.norm_def]
  calc ‖fderiv ℝ h (y, v) (0, e)‖ ≤ ‖fderiv ℝ h (y, v)‖ * ‖((0 : Pos), e)‖ :=
        (fderiv ℝ h (y, v)).le_opNorm _
    _ ≤ M * ‖e‖ := by rw [hw]; exact mul_le_mul_of_nonneg_right (hbh _) (norm_nonneg _)

/-- **The component identity** (bounded `∇h`): `⟪e, J_{h,u}(y)⟫ = ∫ (-h)·∂_e g (y,·)`. -/
theorem adj_op_inner_eq {g h : Phase → ℝ} {C c M : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h)
    (hg0 : ∀ z : Phase, ‖g z‖ ≤ C * expW c z) (hg1 : ∀ z : Phase, ‖fderiv ℝ g z‖ ≤ C * expW c z)
    (hhb : ∀ z : Phase, |h z| ≤ M) (hbh : ∀ z : Phase, ‖fderiv ℝ h z‖ ≤ M) (y e : Pos) (he : ‖e‖ ≤ 1) :
    inner ℝ e (adj_Jvec g h y) = ∫ v : Pos, (-h (y, v)) * fderiv ℝ g (y, v) (0, e) := by
  have hc2 : 0 < c / 2 := by linarith
  have hw1 : ‖((0 : Pos), e)‖ ≤ 1 := by
    rw [Prod.norm_def]
    exact max_le (by simp) he
  have hDG : ∀ v : Pos, fderiv ℝ (fun w : Pos => g (y, w)) v e = fderiv ℝ g (y, v) (0, e) :=
    fun v => adj_fderiv_slice (hg.differentiable (by norm_num)) y v e
  have hGc : Continuous (fun v : Pos => g (y, v)) :=
    hg.continuous.comp (continuous_const.prodMk continuous_id)
  have hHc : Continuous (fun v : Pos => h (y, v)) :=
    hh.continuous.comp (continuous_const.prodMk continuous_id)
  have hDc : Continuous (fun v : Pos => fderiv ℝ (fun w : Pos => g (y, w)) v e) := by
    have : (fun v : Pos => fderiv ℝ (fun w : Pos => g (y, w)) v e) =
        fun v => fderiv ℝ g (y, v) (0, e) := funext hDG
    rw [this]
    exact ((hg.continuous_fderiv (by norm_num)).comp (continuous_const.prodMk continuous_id)).clm_apply
      continuous_const
  have hW : Integrable (fun v : Pos => C * M * expW c ((y, v) : Phase)) :=
    (expW_section_integrable hc y).const_mul (C * M)
  have hW' : Integrable (fun v : Pos => C * M * (expW (c / 2) y * expW (c / 2) v)) :=
    ((expW_integrable hc2).const_mul (expW (c / 2) y)).const_mul (C * M)
  have hDH : ∀ v : Pos, |fderiv ℝ (fun w : Pos => g (y, w)) v e * h (y, v)| ≤
      C * M * (expW (c / 2) y * expW (c / 2) v) := fun v => by
    rw [abs_mul, hDG v]
    have hD' : |fderiv ℝ g (y, v) (0, e)| ≤ C * expW c ((y, v) : Phase) := by
      rw [← Real.norm_eq_abs]
      calc ‖fderiv ℝ g (y, v) (0, e)‖ ≤ ‖fderiv ℝ g (y, v)‖ * ‖((0 : Pos), e)‖ :=
            (fderiv ℝ g (y, v)).le_opNorm _
        _ ≤ (C * expW c ((y, v) : Phase)) * 1 :=
            mul_le_mul (hg1 _) hw1 (norm_nonneg _) (mul_nonneg hC (expW_nonneg _ _))
        _ = C * expW c ((y, v) : Phase) := mul_one _
    calc |fderiv ℝ g (y, v) (0, e)| * |h (y, v)|
        ≤ (C * expW c ((y, v) : Phase)) * M :=
          mul_le_mul hD' (hhb _) (abs_nonneg _) (mul_nonneg hC (expW_nonneg _ _))
      _ = C * M * expW c ((y, v) : Phase) := by ring
      _ ≤ C * M * (expW (c / 2) y * expW (c / 2) v) :=
          mul_le_mul_of_nonneg_left (adj_op_expW_split hc y v) (mul_nonneg hC hM)
  have h2 : Integrable (fun v : Pos => fderiv ℝ (fun w : Pos => g (y, w)) v e * h (y, v)) :=
    Integrable.mono' hW' (hDc.mul hHc).aestronglyMeasurable (ae_of_all _ fun v => by
      rw [Real.norm_eq_abs]; exact hDH v)
  have h3 : Integrable (fun v : Pos => g (y, v) * h (y, v)) := by
    refine Integrable.mono' hW (hGc.mul hHc).aestronglyMeasurable (ae_of_all _ fun v => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    calc ‖g (y, v)‖ * |h (y, v)| ≤ ‖g (y, v)‖ * M := mul_le_mul_of_nonneg_left (hhb _) (norm_nonneg _)
      _ ≤ C * M * expW c ((y, v) : Phase) := by
        have := hg0 (y, v)
        nlinarith [expW_nonneg c ((y, v) : Phase)]
  -- integrability of the vector current
  have hF : Integrable (fun v : Pos => g (y, v) • gradient (fun w : Pos => h (y, w)) v) := by
    have hmeas : Continuous (fun v : Pos => g (y, v) • gradient (fun w : Pos => h (y, w)) v) :=
      hGc.smul ((adj_op_grad_cont hh).comp (continuous_const.prodMk continuous_id))
    refine Integrable.mono' hW hmeas.aestronglyMeasurable (ae_of_all _ fun v => ?_)
    rw [norm_smul]
    calc ‖g (y, v)‖ * ‖gradient (fun w : Pos => h (y, w)) v‖ ≤ ‖g (y, v)‖ * M :=
          mul_le_mul_of_nonneg_left (adj_op_grad_bdd hh hbh y v) (norm_nonneg _)
      _ ≤ C * M * expW c ((y, v) : Phase) := by
        have := hg0 (y, v)
        nlinarith [expW_nonneg c ((y, v) : Phase)]
  have key : ∀ v : Pos, inner ℝ e (g (y, v) • gradient (fun w : Pos => h (y, w)) v) =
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
  rw [hin, adj_ibp_slice (hg.differentiable (by norm_num)) (hh.differentiable (by norm_num)) y e h1 h2 h3]
  rw [← integral_neg]
  congr 1
  funext v
  rw [hDG v]
  ring

end ChaosF.Proofs
