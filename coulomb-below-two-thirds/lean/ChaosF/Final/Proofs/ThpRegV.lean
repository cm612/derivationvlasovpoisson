module

public import ChaosF.Final.Proofs.ThpTail
public import ChaosF.Final.Proofs.ThpFrame1
public import CoulombCutoff.Infra.VP.BoundsParts.FieldTools

/-! # Job T3: velocity integrals with tail bounds (ported from `BoundsParts/FieldTools.lean`).

The log-hypotheses of Part A (`‖∇ log F‖ ≤ B₁`, Hölder bounds of `log F`) are replaced by the
tail bounds `‖∇F(z)‖ ≤ B e^{-c|v|}` and the weighted Hölder bounds of `F` and `∇F`. -/

@[expose] public section

namespace CoulombCutoff.Thp

open MeasureTheory Set

/-- Hölder bound for a velocity integral. -/
theorem thp_vel_holder {F : Phase → ℝ} {c R H γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) (hH0 : 0 ≤ H)
    (hpos : ∀ z, 0 ≤ F z) (hint : ∀ x, Integrable fun v => F (x, v))
    (hR : ∀ x, ∫ v, F (x, v) ≤ R)
    (hH : ∀ x y v : Pos, ‖x - y‖ ≤ 1 →
      |F (x, v) - F (y, v)| ≤ H * Real.exp (-(c * ‖v‖)) * ‖x - y‖ ^ γ) :
    ∀ x y : Pos, |(∫ v, F (x, v)) - ∫ v, F (y, v)| ≤
      (2 * R + H * ∫ v : Pos, Real.exp (-(c * ‖v‖))) * ‖x - y‖ ^ γ := by
  intro x y
  have hIi : Integrable (fun v : Pos => Real.exp (-(c * ‖v‖))) :=
    integrable_exp_neg_const_mul_norm hc
  set I := ∫ v : Pos, Real.exp (-(c * ‖v‖)) with hI
  have hI0 : 0 ≤ I := integral_nonneg fun v => (Real.exp_pos _).le
  have hR0 : 0 ≤ R := (integral_nonneg fun v => hpos (x, v)).trans (hR x)
  have hρ0 : ∀ x, 0 ≤ ∫ v, F (x, v) := fun x => integral_nonneg fun v => hpos _
  have hrγ : 0 ≤ ‖x - y‖ ^ γ := Real.rpow_nonneg (norm_nonneg _) _
  by_cases hr : ‖x - y‖ ≤ 1
  · calc |(∫ v, F (x, v)) - ∫ v, F (y, v)| = |∫ v, (F (x, v) - F (y, v))| := by
          rw [integral_sub (hint x) (hint y)]
      _ ≤ ∫ v, |F (x, v) - F (y, v)| := abs_integral_le_integral_abs
      _ ≤ ∫ v, H * Real.exp (-(c * ‖v‖)) * ‖x - y‖ ^ γ :=
          integral_mono ((hint x).sub (hint y)).abs ((hIi.const_mul H).mul_const _)
            (fun v => hH x y v hr)
      _ = H * I * ‖x - y‖ ^ γ := by rw [integral_mul_const, integral_const_mul]
      _ ≤ (2 * R + H * I) * ‖x - y‖ ^ γ :=
          mul_le_mul_of_nonneg_right (by linarith) hrγ
  · push Not at hr
    have h1 : 1 ≤ ‖x - y‖ ^ γ := Real.one_le_rpow hr.le hγ.le
    calc |(∫ v, F (x, v)) - ∫ v, F (y, v)| ≤ 2 * R := by
          rw [abs_sub_le_iff]; constructor <;> linarith [hR x, hR y, hρ0 x, hρ0 y]
      _ = 2 * R * 1 := (mul_one _).symm
      _ ≤ 2 * R * ‖x - y‖ ^ γ := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ ≤ (2 * R + H * I) * ‖x - y‖ ^ γ :=
          mul_le_mul_of_nonneg_right (by have := mul_nonneg hH0 hI0; linarith) hrγ

/-- Integrability in `v` of a directional spatial derivative under a gradient tail bound. -/
theorem thp_integrable_fderiv_apply {F : Phase → ℝ} {c B : ℝ} (hc : 0 < c)
    (hF : ContDiff ℝ 1 F) (hG : ∀ z, ‖fderiv ℝ F z‖ ≤ B * Real.exp (-(c * ‖z.2‖)))
    (x w : Pos) : Integrable (fun v => fderiv ℝ F (x, v) (w, 0)) := by
  have hdc : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
  have hc' : Continuous fun v : Pos => fderiv ℝ F (x, v) (w, 0) :=
    ((hdc.comp (Continuous.prodMk_right x)).clm_apply continuous_const)
  have hb : Integrable (fun v : Pos => B * ‖w‖ * Real.exp (-(c * ‖v‖))) :=
    (integrable_exp_neg_const_mul_norm hc).const_mul _
  refine hb.mono' hc'.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  have h1 : ‖((w, 0) : Phase)‖ = ‖w‖ := by simp
  rw [h1]
  calc ‖fderiv ℝ F (x, v)‖ * ‖w‖ ≤ (B * Real.exp (-(c * ‖v‖))) * ‖w‖ :=
        mul_le_mul_of_nonneg_right (hG (x, v)) (norm_nonneg _)
    _ = _ := by ring

/-- Differentiation of a velocity integral under a gradient tail bound. -/
theorem thp_vel_C1 {F : Phase → ℝ} {R c B : ℝ} (hc : 0 < c) (hB0 : 0 ≤ B)
    (hF : ContDiff ℝ 1 F) (hpos : ∀ z, 0 ≤ F z) (hFint : Integrable F)
    (hint : ∀ x, Integrable fun v => F (x, v))
    (hR : ∀ x, ∫ v, F (x, v) ≤ R) (hG : ∀ z, ‖fderiv ℝ F z‖ ≤ B * Real.exp (-(c * ‖z.2‖)))
    (hGint : Integrable (fun z => ‖fderiv ℝ F z‖)) :
    ContDiff ℝ 1 (fun x => ∫ v, F (x, v)) ∧ Integrable (fun x => ∫ v, F (x, v)) ∧
      (∀ x, |∫ v, F (x, v)| ≤ R) ∧
      (∀ x, ‖fderiv ℝ (fun x => ∫ v, F (x, v)) x‖ ≤ B * ∫ v : Pos, Real.exp (-(c * ‖v‖))) ∧
      Integrable (fun x => fderiv ℝ (fun x => ∫ v, F (x, v)) x) ∧
      (∫ x, ‖fderiv ℝ (fun x => ∫ v, F (x, v)) x‖ ≤ ∫ z, ‖fderiv ℝ F z‖) ∧
      ∀ x w, fderiv ℝ (fun x => ∫ v, F (x, v)) x w = ∫ v, fderiv ℝ F (x, v) (w, 0) := by
  have hd : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hdc : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
  have hIi : Integrable (fun v : Pos => Real.exp (-(c * ‖v‖))) :=
    integrable_exp_neg_const_mul_norm hc
  set ρ : Pos → ℝ := fun x => ∫ v, F (x, v) with hρ_def
  set F' : Pos → Pos → Pos →L[ℝ] ℝ := fun x v =>
    (fderiv ℝ F (x, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos) with hF'_def
  have hF'c : ∀ x, Continuous (F' x) := fun x =>
    (hdc.comp (Continuous.prodMk_right x)).clm_comp continuous_const
  have hF'c2 : ∀ v, Continuous fun x => F' x v := fun v =>
    (hdc.comp (Continuous.prodMk_left v)).clm_comp continuous_const
  have hF'le : ∀ x v, ‖F' x v‖ ≤ B * Real.exp (-(c * ‖v‖)) := fun x v => by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc ‖fderiv ℝ F (x, v)‖ * ‖ContinuousLinearMap.inl ℝ Pos Pos‖
        ≤ (B * Real.exp (-(c * ‖v‖))) * 1 :=
          mul_le_mul (hG (x, v)) (ContinuousLinearMap.norm_inl_le_one ℝ Pos Pos) (norm_nonneg _)
            (mul_nonneg hB0 (Real.exp_pos _).le)
      _ = _ := mul_one _
  have hF'int : ∀ x, Integrable (F' x) := fun x =>
    (hIi.const_mul B).mono' (hF'c x).aestronglyMeasurable (Filter.Eventually.of_forall (hF'le x))
  have hGv : ∀ x, Integrable (fun v => ‖fderiv ℝ F (x, v)‖) := fun x =>
    ((hIi.const_mul B).mono' ((hdc.comp (Continuous.prodMk_right x)).norm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hG (x, v)))
  have hder : ∀ x, HasFDerivAt ρ (∫ v, F' x v) x := fun x => by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ) Filter.univ_mem
      (Filter.Eventually.of_forall fun x => (hint x).aestronglyMeasurable) (hint x)
      (hF'c x).aestronglyMeasurable (Filter.Eventually.of_forall fun v x _ => hF'le x v)
      (hIi.const_mul B) (Filter.Eventually.of_forall fun v x _ => ?_)
    exact (hd (x, v)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x v)
  have hfd : fderiv ℝ ρ = fun x => ∫ v, F' x v := funext fun x => (hder x).fderiv
  have hfdc : Continuous (fderiv ℝ ρ) := by
    rw [hfd]
    exact continuous_of_dominated (fun x => (hF'c x).aestronglyMeasurable)
      (fun x => Filter.Eventually.of_forall (hF'le x)) (hIi.const_mul B)
      (Filter.Eventually.of_forall hF'c2)
  have hρ0 : ∀ x, 0 ≤ ρ x := fun x => integral_nonneg fun v => hpos _
  have hρint : Integrable ρ := hFint.integral_prod_left
  have hσ : Integrable (fun x => ∫ v, ‖fderiv ℝ F (x, v)‖) := hGint.integral_prod_left
  have hfdle : ∀ x, ‖fderiv ℝ ρ x‖ ≤ ∫ v, ‖fderiv ℝ F (x, v)‖ := fun x => by
    rw [hfd]
    calc ‖∫ v, F' x v‖ ≤ ∫ v, ‖F' x v‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ v, ‖fderiv ℝ F (x, v)‖ := by
          refine integral_mono (hF'int x).norm (hGv x) fun v => ?_
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ Pos Pos))
  have hfdn : Integrable (fun x => ‖fderiv ℝ ρ x‖) :=
    hσ.mono' hfdc.norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by rw [norm_norm]; exact hfdle x)
  have hfdint : Integrable (fderiv ℝ ρ) :=
    hσ.mono' hfdc.aestronglyMeasurable (Filter.Eventually.of_forall hfdle)
  have hbnd : ∀ x, ‖fderiv ℝ ρ x‖ ≤ B * ∫ v : Pos, Real.exp (-(c * ‖v‖)) := fun x =>
    (hfdle x).trans (by
      rw [← integral_const_mul]
      exact integral_mono (hGv x) (hIi.const_mul B) fun v => hG (x, v))
  refine ⟨contDiff_one_iff_fderiv.mpr ⟨fun x => (hder x).differentiableAt, hfdc⟩, hρint,
    fun x => by rw [abs_of_nonneg (hρ0 x)]; exact hR x, hbnd, hfdint, ?_, ?_⟩
  · calc ∫ x, ‖fderiv ℝ ρ x‖ ≤ ∫ x, ∫ v, ‖fderiv ℝ F (x, v)‖ := integral_mono hfdn hσ hfdle
      _ = ∫ z, ‖fderiv ℝ F z‖ := by rw [Measure.volume_eq_prod, integral_prod _ hGint]
  · intro x w
    rw [hfd]
    simp only
    rw [ContinuousLinearMap.integral_apply (hF'int x)]
    rfl

/-- Bounds for the gradient of a velocity integral with derivative formula `D`. -/
theorem thp_vel_fderiv_holder {F : Phase → ℝ} {c B H γ : ℝ} (hc : 0 < c) (hγ : 0 < γ)
    (hB0 : 0 ≤ B) (hH0 : 0 ≤ H) (hF : ContDiff ℝ 1 F)
    (hG : ∀ z, ‖fderiv ℝ F z‖ ≤ B * Real.exp (-(c * ‖z.2‖)))
    (hH : ∀ x y v : Pos, ‖x - y‖ ≤ 1 →
      ‖fderiv ℝ F (x, v) - fderiv ℝ F (y, v)‖ ≤ H * Real.exp (-(c * ‖v‖)) * ‖x - y‖ ^ γ)
    {D : Pos → Pos →L[ℝ] ℝ} (hD : ∀ x w, D x w = ∫ v, fderiv ℝ F (x, v) (w, 0)) :
    (∀ x, ‖D x‖ ≤ B * ∫ v : Pos, Real.exp (-(c * ‖v‖))) ∧
      ∀ x y : Pos, ‖D x - D y‖ ≤ (2 * (B * ∫ v : Pos, Real.exp (-(c * ‖v‖))) +
        H * ∫ v : Pos, Real.exp (-(c * ‖v‖))) * ‖x - y‖ ^ γ := by
  have hIi : Integrable (fun v : Pos => Real.exp (-(c * ‖v‖))) :=
    integrable_exp_neg_const_mul_norm hc
  set I := ∫ v : Pos, Real.exp (-(c * ‖v‖)) with hI
  have hI0 : 0 ≤ I := integral_nonneg fun v => (Real.exp_pos _).le
  have hw : ∀ (w : Pos) (L : Phase →L[ℝ] ℝ), ‖L (w, 0)‖ ≤ ‖L‖ * ‖w‖ := fun w L => by
    have h1 : ‖((w, 0) : Phase)‖ = ‖w‖ := by simp
    exact (L.le_opNorm _).trans (le_of_eq (by rw [h1]))
  have hbD : ∀ x, ‖D x‖ ≤ B * I := fun x => by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hB0 hI0) (fun w => ?_)
    rw [hD x w]
    calc ‖∫ v, fderiv ℝ F (x, v) (w, 0)‖ ≤ ∫ v, ‖fderiv ℝ F (x, v) (w, 0)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ v, B * Real.exp (-(c * ‖v‖)) * ‖w‖ :=
          integral_mono (thp_integrable_fderiv_apply hc hF hG x w).norm
            ((hIi.const_mul B).mul_const _) fun v =>
            (hw w _).trans (mul_le_mul_of_nonneg_right (hG (x, v)) (norm_nonneg _))
      _ = B * I * ‖w‖ := by rw [integral_mul_const, integral_const_mul]
  refine ⟨hbD, fun x y => ?_⟩
  have hI2 : 0 ≤ 2 * (B * I) + H * I := by positivity
  have hrγ : 0 ≤ ‖x - y‖ ^ γ := Real.rpow_nonneg (norm_nonneg _) _
  by_cases hr : ‖x - y‖ ≤ 1
  · refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hI2 hrγ) (fun w => ?_)
    rw [show (D x - D y) w = D x w - D y w from rfl, hD x w, hD y w,
      ← integral_sub (thp_integrable_fderiv_apply hc hF hG x w)
        (thp_integrable_fderiv_apply hc hF hG y w)]
    calc ‖∫ v, (fderiv ℝ F (x, v) (w, 0) - fderiv ℝ F (y, v) (w, 0))‖
        ≤ ∫ v, ‖fderiv ℝ F (x, v) (w, 0) - fderiv ℝ F (y, v) (w, 0)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ v, H * Real.exp (-(c * ‖v‖)) * ‖x - y‖ ^ γ * ‖w‖ := by
          refine integral_mono
            ((thp_integrable_fderiv_apply hc hF hG x w).sub
              (thp_integrable_fderiv_apply hc hF hG y w)).norm
            (((hIi.const_mul H).mul_const _).mul_const _) fun v => ?_
          rw [← show ∀ (A B : Phase →L[ℝ] ℝ), (A - B) (w, 0) = A (w, 0) - B (w, 0) from
            fun A B => rfl]
          exact (hw w _).trans (mul_le_mul_of_nonneg_right (hH x y v hr) (norm_nonneg _))
      _ = H * I * ‖x - y‖ ^ γ * ‖w‖ := by
          rw [integral_mul_const, integral_mul_const, integral_const_mul]
      _ ≤ (2 * (B * I) + H * I) * ‖x - y‖ ^ γ * ‖w‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          apply mul_le_mul_of_nonneg_right _ hrγ
          nlinarith [mul_nonneg hB0 hI0]
  · push Not at hr
    have h1 : 1 ≤ ‖x - y‖ ^ γ := Real.one_le_rpow hr.le hγ.le
    calc ‖D x - D y‖ ≤ ‖D x‖ + ‖D y‖ := norm_sub_le _ _
      _ ≤ 2 * (B * I) := by linarith [hbD x, hbD y]
      _ = 2 * (B * I) * 1 := (mul_one _).symm
      _ ≤ 2 * (B * I) * ‖x - y‖ ^ γ := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (2 * (B * I) + H * I) * ‖x - y‖ ^ γ :=
          mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hH0 hI0]) hrγ

end CoulombCutoff.Thp
