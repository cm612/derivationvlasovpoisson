module

public import CoulombCutoff.Long.S2Law.VPLongDatum
public import CoulombCutoff.Infra.VP.BoundsParts.FieldTools

/-!
# Bounds on `[-1, T+1]` for rev3 data, II: velocity integrals with a weight (B.2.9)

Part of the proof of `vp_bounds_long` (rev3 R3.2.1, L514-540; node B.2.9). Realises the steps
"the corresponding spatial modulus of `f_t` has the additional factor `⟨v⟩^{-n}`. Hence `ρ_{f_t}`
is Hölder continuous" (L530-532) and "integration in velocity" (L538): for `F : ℝ³ × ℝ³ → ℝ`
whose spatial modulus, resp. spatial derivative, is dominated by an integrable weight `g(v)`,
`ρ(x) = ∫ F(x, v) dv` is Hölder, resp. `C¹` with bounded, integrable and Hölder gradient.

Lean form: the analogues of `velocityIntegral_holder`, `velocityIntegral_C1`,
`velocityIntegral_fderiv_holder` (Stage A, `Infra/VP/BoundsParts/FieldTools.lean`), whose
hypotheses are on `log F` (short data); here they are weighted bounds `≤ H ‖x - y‖^γ g(v)`,
`‖∇F(x, v)‖ ≤ g(v)` (for rev3 data `g ≍ ⟨v⟩^{-n}`).

Main declarations: `vpLong_velocityIntegral_holder`, `vpLong_velocityIntegral_C1`,
`vpLong_velocityIntegral_fderiv_holder`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set

/-- Velocity integrals with a weighted local modulus are Hölder (rev3 L530-532): if
`|F(x,v) - F(y,v)| ≤ H ‖x - y‖^γ g(v)` for `‖x - y‖ ≤ 1` and `|∫ F(x, ·)| ≤ R`, then
`|ρ(x) - ρ(y)| ≤ (H ∫g + 2R) ‖x - y‖^γ` for all `x, y`. -/
theorem vpLong_velocityIntegral_holder {F : Phase → ℝ} {g : Pos → ℝ} {H R γ : ℝ} (hγ : 0 < γ)
    (hH : 0 ≤ H) (hint : ∀ x, Integrable fun v => F (x, v)) (hg : Integrable g)
    (hg0 : ∀ v, 0 ≤ g v) (hR : ∀ x, |∫ v, F (x, v)| ≤ R)
    (hloc : ∀ x y v, ‖x - y‖ ≤ 1 → |F (x, v) - F (y, v)| ≤ H * ‖x - y‖ ^ γ * g v) :
    ∀ x y, |(∫ v, F (x, v)) - ∫ v, F (y, v)| ≤ (H * (∫ v, g v) + 2 * R) * ‖x - y‖ ^ γ := by
  intro x y
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR x)
  have hI0 : 0 ≤ ∫ v, g v := integral_nonneg hg0
  set r := ‖x - y‖ with hr_def
  have hrγ : 0 ≤ r ^ γ := Real.rpow_nonneg (norm_nonneg _) _
  by_cases hr : r ≤ 1
  · calc |(∫ v, F (x, v)) - ∫ v, F (y, v)| = |∫ v, (F (x, v) - F (y, v))| := by
          rw [integral_sub (hint x) (hint y)]
      _ ≤ ∫ v, |F (x, v) - F (y, v)| := abs_integral_le_integral_abs
      _ ≤ ∫ v, H * r ^ γ * g v :=
          integral_mono ((hint x).sub (hint y)).abs (hg.const_mul _) (fun v => hloc x y v hr)
      _ = H * r ^ γ * ∫ v, g v := integral_const_mul _ _
      _ ≤ H * r ^ γ * (∫ v, g v) + 2 * R * r ^ γ := le_add_of_nonneg_right (by positivity)
      _ = _ := by ring
  · push Not at hr
    have h1 : 1 ≤ r ^ γ := Real.one_le_rpow hr.le hγ.le
    calc _ ≤ |∫ v, F (x, v)| + |∫ v, F (y, v)| := abs_sub _ _
      _ ≤ 2 * R := by linarith [hR x, hR y]
      _ ≤ 2 * R * r ^ γ := by nlinarith [mul_le_mul_of_nonneg_left h1 hR0]
      _ ≤ H * (∫ v, g v) * r ^ γ + 2 * R * r ^ γ := le_add_of_nonneg_left (by positivity)
      _ = _ := by ring

/-- Differentiation of velocity integrals under a weight (rev3 L532-534): if `F ∈ C¹` with
`‖∇F(x, v)‖ ≤ g(v)`, `g` integrable, and `‖∇F‖ ≤ G` with `G` integrable on phase space, then
`ρ = ∫ F(·, v) dv ∈ C¹`, `∇ρ(x) = ∫ ∇F(x, v) ∘ inl dv`, `‖∇ρ‖ ≤ ∫ g`, `∇ρ` is integrable and
`∫ ‖∇ρ‖ ≤ ∫ G`. -/
theorem vpLong_velocityIntegral_C1 {F : Phase → ℝ} {g : Pos → ℝ} {G : Phase → ℝ}
    (hF : ContDiff ℝ 1 F) (hint : ∀ x, Integrable fun v => F (x, v)) (hg : Integrable g)
    (hgb : ∀ x v, ‖fderiv ℝ F (x, v)‖ ≤ g v) (hG : Integrable G)
    (hGx : ∀ x, Integrable fun v => G (x, v)) (hGb : ∀ z, ‖fderiv ℝ F z‖ ≤ G z) :
    ContDiff ℝ 1 (fun x => ∫ v, F (x, v)) ∧
      (∀ x, fderiv ℝ (fun x => ∫ v, F (x, v)) x =
        ∫ v, (fderiv ℝ F (x, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos)) ∧
      (∀ x, ‖fderiv ℝ (fun x => ∫ v, F (x, v)) x‖ ≤ ∫ v, g v) ∧
      Integrable (fun x => fderiv ℝ (fun x => ∫ v, F (x, v)) x) ∧
      ∫ x, ‖fderiv ℝ (fun x => ∫ v, F (x, v)) x‖ ≤ ∫ z, G z := by
  have hd : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hdc : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
  set ρ : Pos → ℝ := fun x => ∫ v, F (x, v) with hρ_def
  set F' : Pos → Pos → Pos →L[ℝ] ℝ := fun x v =>
    (fderiv ℝ F (x, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos) with hF'_def
  have hF'c : ∀ x, Continuous (F' x) := fun x =>
    (hdc.comp (Continuous.prodMk_right x)).clm_comp continuous_const
  have hF'c2 : ∀ v, Continuous fun x => F' x v := fun v =>
    (hdc.comp (Continuous.prodMk_left v)).clm_comp continuous_const
  have hF'le : ∀ x v, ‖F' x v‖ ≤ ‖fderiv ℝ F (x, v)‖ := fun x v => by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc _ ≤ ‖fderiv ℝ F (x, v)‖ * 1 := mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.norm_inl_le_one ℝ Pos Pos) (norm_nonneg _)
      _ = _ := mul_one _
  have hF'b : ∀ x v, ‖F' x v‖ ≤ g v := fun x v => (hF'le x v).trans (hgb x v)
  have hF'int : ∀ x, Integrable (F' x) := fun x =>
    hg.mono' (hF'c x).aestronglyMeasurable (Filter.Eventually.of_forall (hF'b x))
  have hder : ∀ x, HasFDerivAt ρ (∫ v, F' x v) x := fun x => by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ) Filter.univ_mem
      (Filter.Eventually.of_forall fun x => (hint x).aestronglyMeasurable) (hint x)
      (hF'c x).aestronglyMeasurable (Filter.Eventually.of_forall fun v x _ => hF'b x v)
      hg (Filter.Eventually.of_forall fun v x _ => ?_)
    exact (hd (x, v)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x v)
  have hfd : fderiv ℝ ρ = fun x => ∫ v, F' x v := funext fun x => (hder x).fderiv
  have hfdc : Continuous (fderiv ℝ ρ) := by
    rw [hfd]
    exact continuous_of_dominated (fun x => (hF'c x).aestronglyMeasurable)
      (fun x => Filter.Eventually.of_forall (hF'b x)) hg (Filter.Eventually.of_forall hF'c2)
  have hfdG : ∀ x, ‖fderiv ℝ ρ x‖ ≤ ∫ v, G (x, v) := fun x => by
    rw [hfd]
    calc ‖∫ v, F' x v‖ ≤ ∫ v, ‖F' x v‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ v, G (x, v) :=
          integral_mono (hF'int x).norm (hGx x) (fun v => (hF'le x v).trans (hGb _))
  have hGint : Integrable (fun x => ∫ v, G (x, v)) := hG.integral_prod_left
  have hfdint : Integrable (fderiv ℝ ρ) :=
    hGint.mono' hfdc.aestronglyMeasurable (Filter.Eventually.of_forall hfdG)
  refine ⟨contDiff_one_iff_fderiv.mpr ⟨fun x => (hder x).differentiableAt, hfdc⟩,
    fun x => by rw [hfd], fun x => ?_, hfdint, ?_⟩
  · rw [hfd]
    calc ‖∫ v, F' x v‖ ≤ ∫ v, ‖F' x v‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ v, g v := integral_mono (hF'int x).norm hg (hF'b x)
  · calc ∫ x, ‖fderiv ℝ ρ x‖ ≤ ∫ x, ∫ v, G (x, v) := integral_mono hfdint.norm hGint hfdG
      _ = ∫ z, G z := by rw [Measure.volume_eq_prod, integral_prod _ hG]

/-- Hölder bound for the gradient of a velocity integral (rev3 L536-538, "integration in
velocity"): with `∇ρ(x) = ∫ ∇F(x, v) ∘ inl dv`, `‖∇F(x, v)‖ ≤ g(v)` and
`‖∇F(x,v) - ∇F(y,v)‖ ≤ H ‖x - y‖^γ g(v)` for `‖x - y‖ ≤ 1`,
`‖∇ρ(x) - ∇ρ(y)‖ ≤ (H + 2) (∫ g) ‖x - y‖^γ` for all `x, y`. -/
theorem vpLong_velocityIntegral_fderiv_holder {F : Phase → ℝ} {g : Pos → ℝ} {H γ : ℝ}
    (hγ : 0 < γ) (hH : 0 ≤ H) (hF : ContDiff ℝ 1 F) (hg : Integrable g) (hg0 : ∀ v, 0 ≤ g v)
    (hgb : ∀ x v, ‖fderiv ℝ F (x, v)‖ ≤ g v)
    (hfd : ∀ x, fderiv ℝ (fun x => ∫ v, F (x, v)) x =
        ∫ v, (fderiv ℝ F (x, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos))
    (hloc : ∀ x y v, ‖x - y‖ ≤ 1 →
      ‖fderiv ℝ F (x, v) - fderiv ℝ F (y, v)‖ ≤ H * ‖x - y‖ ^ γ * g v) :
    ∀ x y, ‖fderiv ℝ (fun x => ∫ v, F (x, v)) x - fderiv ℝ (fun x => ∫ v, F (x, v)) y‖ ≤
      (H + 2) * (∫ v, g v) * ‖x - y‖ ^ γ := by
  intro x y
  have hI0 : 0 ≤ ∫ v, g v := integral_nonneg hg0
  have hdc : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
  set F' : Pos → Pos → Pos →L[ℝ] ℝ := fun x v =>
    (fderiv ℝ F (x, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos) with hF'_def
  have hF'c : ∀ x, Continuous (F' x) := fun x =>
    (hdc.comp (Continuous.prodMk_right x)).clm_comp continuous_const
  have hcomp : ∀ L : Phase →L[ℝ] ℝ, ‖L.comp (ContinuousLinearMap.inl ℝ Pos Pos)‖ ≤ ‖L‖ := by
    intro L
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc _ ≤ ‖L‖ * 1 := mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.norm_inl_le_one ℝ Pos Pos) (norm_nonneg _)
      _ = _ := mul_one _
  have hF'b : ∀ x v, ‖F' x v‖ ≤ g v := fun x v => (hcomp _).trans (hgb x v)
  have hF'int : ∀ x, Integrable (F' x) := fun x =>
    hg.mono' (hF'c x).aestronglyMeasurable (Filter.Eventually.of_forall (hF'b x))
  have hsub : ∀ v, ‖F' x v - F' y v‖ ≤ ‖fderiv ℝ F (x, v) - fderiv ℝ F (y, v)‖ := by
    intro v
    have e : F' x v - F' y v = (fderiv ℝ F (x, v) - fderiv ℝ F (y, v)).comp
        (ContinuousLinearMap.inl ℝ Pos Pos) := by
      simp only [F', ContinuousLinearMap.sub_comp]
    rw [e]; exact hcomp _
  rw [hfd x, hfd y, ← integral_sub (hF'int x) (hF'int y)]
  set r := ‖x - y‖ with hr_def
  have hrγ : 0 ≤ r ^ γ := Real.rpow_nonneg (norm_nonneg _) _
  by_cases hr : r ≤ 1
  · calc ‖∫ v, (F' x v - F' y v)‖ ≤ ∫ v, ‖F' x v - F' y v‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ v, H * r ^ γ * g v := integral_mono ((hF'int x).sub (hF'int y)).norm
          (hg.const_mul _) (fun v => (hsub v).trans (hloc x y v hr))
      _ = H * r ^ γ * ∫ v, g v := integral_const_mul _ _
      _ ≤ H * r ^ γ * (∫ v, g v) + 2 * (∫ v, g v) * r ^ γ := le_add_of_nonneg_right (by positivity)
      _ = _ := by ring
  · push Not at hr
    have h1 : 1 ≤ r ^ γ := Real.one_le_rpow hr.le hγ.le
    calc ‖∫ v, (F' x v - F' y v)‖ ≤ ∫ v, ‖F' x v - F' y v‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ v, 2 * g v := integral_mono ((hF'int x).sub (hF'int y)).norm (hg.const_mul _)
          (fun v => (norm_sub_le _ _).trans (by linarith [hF'b x v, hF'b y v]))
      _ = 2 * ∫ v, g v := integral_const_mul _ _
      _ ≤ 2 * (∫ v, g v) * r ^ γ := by nlinarith [mul_le_mul_of_nonneg_left h1 hI0]
      _ ≤ H * (∫ v, g v) * r ^ γ + 2 * (∫ v, g v) * r ^ γ := le_add_of_nonneg_left (by positivity)
      _ = _ := by ring

end CoulombCutoff
