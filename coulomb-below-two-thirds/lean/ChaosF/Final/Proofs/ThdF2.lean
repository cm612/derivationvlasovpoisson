module

public import ChaosF.Final.Proofs.ThdF1
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Thermal potential, K1: the key identity `int ‖y‖⁻¹ (Dh(x-y) e) dy = - int ⟪K(x-y), e⟫ h(y) dy`.

Proof: integration by parts against the regularised kernel `g_ε = (sqrt(‖y‖^2+ε^2))⁻¹`, then the limit `ε → 0`
by dominated convergence (the bounds of `ThdF1`), and the substitution `y ↦ x - y`. -/

@[expose] public section

namespace ChaosF.Thd

open MeasureTheory Set Filter Topology
open scoped ContDiff

lemma thd_kernel_inner (y e : Pos) :
    inner ℝ (CoulombCutoff.coulombKernel 1 y) e = (‖y‖ ^ 3)⁻¹ * inner ℝ y e := by
  unfold CoulombCutoff.coulombKernel
  rw [real_inner_smul_left]
  ring

lemma thdReg_continuous {ε : ℝ} (hε : 0 < ε) : Continuous (thdReg ε) := by
  unfold thdReg
  exact Continuous.inv₀ (by fun_prop) (fun y => (thdReg_sqrt_pos hε y).ne')

lemma thdReg_fderiv_cont {ε : ℝ} (hε : 0 < ε) (e : Pos) :
    Continuous (fun y => fderiv ℝ (thdReg ε) y e) := by
  have : (fun y => fderiv ℝ (thdReg ε) y e)
      = fun y => -(inner ℝ y e) / Real.sqrt (‖y‖ ^ 2 + ε ^ 2) ^ 3 :=
    funext fun y => thdReg_fderiv_apply hε y e
  rw [this]
  exact Continuous.div (by fun_prop) (by fun_prop) (fun y => pow_ne_zero _ (thdReg_sqrt_pos hε y).ne')

theorem thd_K1 {h : Pos → ℝ} {A c : ℝ} (hc : 0 < c) (hh : ContDiff ℝ 1 h)
    (hb : ∀ z, |h z| ≤ A * Real.exp (-(c * ‖z‖)))
    (hd : ∀ z, ‖fderiv ℝ h z‖ ≤ A * Real.exp (-(c * ‖z‖))) (x e : Pos) :
    (∫ y : Pos, ‖y‖⁻¹ * fderiv ℝ h (x - y) e) =
      -(∫ y : Pos, inner ℝ (CoulombCutoff.coulombKernel 1 (x - y)) e * h y) := by
  have hA : 0 ≤ A := by
    have := (norm_nonneg (fderiv ℝ h 0)).trans (hd 0)
    simpa using this
  -- the reflected function `u y = h (x - y)`
  set u : Pos → ℝ := fun y => h (x - y) with hu_def
  have hu_fd : ∀ y w, fderiv ℝ u y w = -(fderiv ℝ h (x - y) w) := by
    intro y w
    have hcomp : HasFDerivAt (fun y : Pos => x - y) (-(ContinuousLinearMap.id ℝ Pos)) y :=
      (hasFDerivAt_id y).const_sub x
    have hh' : HasFDerivAt h (fderiv ℝ h (x - y)) (x - y) :=
      (hh.differentiable one_ne_zero (x - y)).hasFDerivAt
    have hu' : HasFDerivAt u ((fderiv ℝ h (x - y)).comp (-(ContinuousLinearMap.id ℝ Pos))) y :=
      hh'.comp y hcomp
    rw [hu'.fderiv]
    simp
  have hu_has : ∀ y, HasFDerivAt u (fderiv ℝ u y) y := fun y =>
    ((hh.differentiable one_ne_zero (x - y)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).const_sub x)).differentiableAt.hasFDerivAt
  have hcont_h : Continuous h := hh.continuous
  have hcont_fd : Continuous (fderiv ℝ h) := hh.continuous_fderiv one_ne_zero
  have hcont_u : Continuous u := hcont_h.comp (continuous_const.sub continuous_id)
  have hcont_du : ∀ e : Pos, Continuous (fun y => fderiv ℝ u y e) := by
    intro e
    have : (fun y => fderiv ℝ u y e) = fun y => -(fderiv ℝ h (x - y) e) :=
      funext fun y => hu_fd y e
    rw [this]
    exact ((hcont_fd.comp (continuous_const.sub continuous_id)).clm_apply continuous_const).neg
  have hshift : Integrable (fun y : Pos => A * Real.exp (-(c * ‖x - y‖))) :=
    (thd_shift_int hc x).const_mul A
  have hu_bd : ∀ y, ‖u y‖ ≤ A * Real.exp (-(c * ‖x - y‖)) := fun y => by
    simpa [hu_def, Real.norm_eq_abs] using hb (x - y)
  have hdu_bd : ∀ y, ‖fderiv ℝ u y e‖ ≤ ‖e‖ * (A * Real.exp (-(c * ‖x - y‖))) := by
    intro y
    rw [hu_fd, norm_neg]
    have h1 : ‖fderiv ℝ h (x - y) e‖ ≤ ‖fderiv ℝ h (x - y)‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ _
    have h2 := mul_le_mul_of_nonneg_right (hd (x - y)) (norm_nonneg e)
    linarith [mul_comm (A * Real.exp (-(c * ‖x - y‖))) ‖e‖]
  -- integration by parts for each regularisation
  have hIBP : ∀ n : ℕ, (∫ y : Pos, thdReg (thdEps n) y * fderiv ℝ u y e)
      = -(∫ y : Pos, fderiv ℝ (thdReg (thdEps n)) y e * u y) := by
    intro n
    have hε := thdEps_pos n
    have hf'g : Integrable (fun y => fderiv ℝ (thdReg (thdEps n)) y e * u y) := by
      refine Integrable.mono' (hshift.const_mul (‖e‖ * (thdEps n ^ 2)⁻¹)) ?_ ?_
      · exact ((thdReg_fderiv_cont hε e).mul hcont_u).aestronglyMeasurable
      · refine Eventually.of_forall fun y => ?_
        rw [norm_mul]
        exact mul_le_mul (thdReg_fderiv_le_eps hε y e) (hu_bd y) (norm_nonneg _)
          (mul_nonneg (norm_nonneg e) (inv_nonneg.2 (sq_nonneg _)))
    have hfg : Integrable (fun y => thdReg (thdEps n) y * u y) := by
      refine Integrable.mono' (hshift.const_mul (thdEps n)⁻¹) ?_ ?_
      · exact ((thdReg_continuous hε).mul hcont_u).aestronglyMeasurable
      · refine Eventually.of_forall fun y => ?_
        rw [norm_mul, Real.norm_of_nonneg (thdReg_nonneg _ _)]
        exact mul_le_mul (thdReg_le_eps_inv hε y) (hu_bd y) (norm_nonneg _) (inv_nonneg.2 hε.le)
    have hfg' : Integrable (fun y => thdReg (thdEps n) y * fderiv ℝ u y e) := by
      refine Integrable.mono' (hshift.const_mul ((thdEps n)⁻¹ * ‖e‖)) ?_ ?_
      · exact ((thdReg_continuous hε).mul (hcont_du e)).aestronglyMeasurable
      · refine Eventually.of_forall fun y => ?_
        rw [norm_mul, Real.norm_of_nonneg (thdReg_nonneg _ _)]
        exact le_of_le_of_eq
            (mul_le_mul (thdReg_le_eps_inv hε y) (hdu_bd y) (norm_nonneg _) (inv_nonneg.2 hε.le))
            (by ring)
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hf'g hfg' hfg
      (fun y _ => (thdReg_hasFDerivAt hε y).differentiableAt) (fun y _ => (hu_has y).differentiableAt)
  -- the limit `ε → 0` on the left-hand side
  have hL : Tendsto (fun n : ℕ => ∫ y : Pos, thdReg (thdEps n) y * fderiv ℝ u y e) atTop
      (𝓝 (∫ y : Pos, ‖y‖⁻¹ * fderiv ℝ u y e)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun y => (A * ‖e‖) * (‖y‖⁻¹ * Real.exp (-(c * ‖x - y‖)))) (fun n => ?_)
      ((thd_inv_int hc x).const_mul _) (fun n => ?_) ?_
    · exact ((thdReg_continuous (thdEps_pos n)).mul (hcont_du e)).aestronglyMeasurable
    · filter_upwards [Measure.ae_ne volume (0 : Pos)] with y hy
      rw [norm_mul, Real.norm_of_nonneg (thdReg_nonneg _ _)]
      exact le_of_le_of_eq
            (mul_le_mul (thdReg_le_norm_inv _ hy) (hdu_bd y) (norm_nonneg _) (inv_nonneg.2 (norm_nonneg _)))
            (by ring)
    · filter_upwards [Measure.ae_ne volume (0 : Pos)] with y hy
      exact (thdReg_tendsto hy).mul_const _
  -- the limit `ε → 0` on the right-hand side
  have hM : Tendsto (fun n : ℕ => ∫ y : Pos, fderiv ℝ (thdReg (thdEps n)) y e * u y) atTop
      (𝓝 (∫ y : Pos, -(inner ℝ (CoulombCutoff.coulombKernel 1 y) e) * u y)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun y => (A * ‖e‖) * ((‖y‖ ^ 2)⁻¹ * Real.exp (-(c * ‖x - y‖)))) (fun n => ?_)
      ((thd_sq_int hc x).const_mul _) (fun n => ?_) ?_
    · exact ((thdReg_fderiv_cont (thdEps_pos n) e).mul hcont_u).aestronglyMeasurable
    · refine Eventually.of_forall fun y => ?_
      rw [norm_mul]
      exact le_of_le_of_eq
        (mul_le_mul (thdReg_fderiv_le_sq (thdEps_pos n) y e) (hu_bd y) (norm_nonneg _)
          (mul_nonneg (norm_nonneg e) (inv_nonneg.2 (sq_nonneg _))))
        (by ring)
    · filter_upwards [Measure.ae_ne volume (0 : Pos)] with y hy
      have heq : -(inner ℝ (CoulombCutoff.coulombKernel 1 y) e) * u y
          = -(inner ℝ y e) / ‖y‖ ^ 3 * u y := by
        rw [thd_kernel_inner]; ring
      rw [heq]
      exact (thdReg_fderiv_tendsto hy e).mul_const _
  -- identify the two limits
  have hLM : (∫ y : Pos, ‖y‖⁻¹ * fderiv ℝ u y e)
      = -(∫ y : Pos, -(inner ℝ (CoulombCutoff.coulombKernel 1 y) e) * u y) := by
    have hL' := Tendsto.congr (fun n => hIBP n) hL
    exact tendsto_nhds_unique hL' hM.neg
  have e1 : (∫ y : Pos, ‖y‖⁻¹ * fderiv ℝ u y e) = -(∫ y : Pos, ‖y‖⁻¹ * fderiv ℝ h (x - y) e) := by
    simp only [hu_fd, mul_neg, integral_neg]
  have e2 : (∫ y : Pos, -(inner ℝ (CoulombCutoff.coulombKernel 1 y) e) * u y)
      = -(∫ y : Pos, inner ℝ (CoulombCutoff.coulombKernel 1 y) e * h (x - y)) := by
    simp only [hu_def, neg_mul, integral_neg]
  have hsub : (∫ y : Pos, inner ℝ (CoulombCutoff.coulombKernel 1 (x - y)) e * h y)
      = ∫ y : Pos, inner ℝ (CoulombCutoff.coulombKernel 1 y) e * h (x - y) := by
    have := integral_sub_left_eq_self (fun y : Pos => inner ℝ (CoulombCutoff.coulombKernel 1 y) e * h (x - y)) volume x
    simpa [sub_sub_cancel] using this
  rw [e1, e2] at hLM
  rw [hsub]
  linarith

end ChaosF.Thd
