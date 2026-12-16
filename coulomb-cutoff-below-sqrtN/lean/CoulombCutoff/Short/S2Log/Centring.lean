module

public import CoulombCutoff.Short.S2Log.Bounds
public import CoulombCutoff.Short.S2Log.FieldError
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Centring of the score (R4.2.3)

Realises the unnumbered claim R4.2.3 of rev4 §2.1 (node A.S2.4): for `ψ_t = ∇_v log f_t` and an
odd force `Q`, `Π₂ h^Q_t = ψ_t(z) · (Q * ρ_t)(x)` and `Π₁ Π₂ h^Q_t = 0`, "by integration in
velocity" (`∫ f_t ∇_v log f_t dv = 0`).  Also `Π₁ h = Π₂ h` (symmetry of `h^Q` for odd `Q`),
which is what makes the expansion of `UQ` match `(1 - Π₁)(1 - Π₂)`.

Lean form (the hypothesis `0 < c'` is needed for integrability, from `f_t ≲ e^{-c'|v|}`; the
zero mean is Mathlib's integration by parts `integral_bilinear_fderiv_right_eq_neg_left_of_integrable`
with `f ψ = ∇_v f`): `Q` is odd, measurable and bounded (`K_ε` is); the integrability needed comes from
`VPBounds` (`f_t ≲ e^{-c'|v|}`, `|∇ log f_t| ≤ C`).  `(Q * ρ_t)(x) = ∫ ρ_t(y) Q(x - y) dy`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set

section
variable {ω c' C : ℝ} {f : ℝ → Phase → ℝ} {t : ℝ}

/-- `v ↦ log f_t(x, v)` is differentiable. -/
lemma VPBounds.differentiable_logf_slice (hb : VPBounds ω f t c' C) (x : Pos) :
    Differentiable ℝ (fun v : Pos => Real.log (f t (x, v))) := fun v =>
  ((hb.logContDiff.differentiable (by norm_num)) (x, v)).comp v
    ((differentiableAt_const x).prodMk differentiableAt_id)

/-- The velocity derivative of `log f_t` is the restriction of its full derivative. -/
lemma VPBounds.fderiv_logf_slice (hb : VPBounds ω f t c' C) (x v : Pos) :
    fderiv ℝ (fun v : Pos => Real.log (f t (x, v))) v =
      (fderiv ℝ (fun z => Real.log (f t z)) (x, v)).comp (ContinuousLinearMap.inr ℝ Pos Pos) := by
  have hd : DifferentiableAt ℝ (fun z => Real.log (f t z)) (x, v) :=
    (hb.logContDiff.differentiable (by norm_num)) (x, v)
  have := hd.hasFDerivAt.comp v ((hasFDerivAt_const x v).prodMk (hasFDerivAt_id v))
  exact this.fderiv

/-- The score is the Riesz representative of the velocity derivative of `log f_t`. -/
lemma score_eq_toDual_symm (x v : Pos) : score f t (x, v) =
    (InnerProductSpace.toDual ℝ Pos).symm (fderiv ℝ (fun v : Pos => Real.log (f t (x, v))) v) := rfl

/-- `|ψ_t| ≤ C` from `‖∇ log f_t‖ ≤ C`. -/
lemma VPBounds.norm_score_le (hb : VPBounds ω f t c' C) (z : Phase) : ‖score f t z‖ ≤ C := by
  obtain ⟨x, v⟩ := z
  rw [score_eq_toDual_symm, LinearIsometryEquiv.norm_map, hb.fderiv_logf_slice]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h2 : ‖ContinuousLinearMap.inr ℝ Pos Pos‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
    simp
  calc _ ≤ C * 1 := mul_le_mul (hb.grad_log_le _) h2 (norm_nonneg _) hb.C_pos.le
    _ = C := mul_one _

/-- The score `ψ_t` is continuous (`log f_t` is `C²`). -/
lemma VPBounds.continuous_score (hb : VPBounds ω f t c' C) : Continuous (score f t) := by
  have h1 : Continuous (fun z : Phase => fderiv ℝ (fun z => Real.log (f t z)) z) :=
    hb.logContDiff.continuous_fderiv (by norm_num)
  have h2 : Continuous (fun z : Phase => (fderiv ℝ (fun z => Real.log (f t z)) z).comp
      (ContinuousLinearMap.inr ℝ Pos Pos)) := by
    exact h1.clm_comp continuous_const
  have : score f t = fun z => (InnerProductSpace.toDual ℝ Pos).symm
      ((fderiv ℝ (fun z => Real.log (f t z)) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) := by
    funext ⟨x, v⟩
    rw [score_eq_toDual_symm, hb.fderiv_logf_slice]
  rw [this]
  exact (InnerProductSpace.toDual ℝ Pos).symm.continuous.comp h2

/-- `v ↦ f_t(x,v) ψ_t(x,v)` is integrable. -/
lemma VPBounds.integrable_f_score (hb : VPBounds ω f t c' C) (hc : 0 < c') (x : Pos) :
    Integrable (fun v : Pos => f t (x, v) • score f t (x, v)) := by
  refine Integrable.mono' ((integrable_exp_neg_norm hc).const_mul (C * C)) ?_
    (Filter.Eventually.of_forall fun v => ?_)
  · have h1 : Continuous (fun v : Pos => f t (x, v)) :=
      hb.continuous_f.comp (Continuous.prodMk_right x)
    have h2 : Continuous (fun v : Pos => score f t (x, v)) :=
      hb.continuous_score.comp (Continuous.prodMk_right x)
    exact (h1.smul h2).aestronglyMeasurable
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hb.pos _)]
    calc _ ≤ (C * Real.exp (-(c' * ‖v‖))) * C :=
          mul_le_mul (hb.decay (x, v)) (hb.norm_score_le (x, v)) (norm_nonneg _) (by
            have := hb.C_pos; positivity)
      _ = _ := by ring

/-- Zero mean of the score: `∫ f_t(x, v) ψ_t(x, v) dv = 0` (integration by parts: `f ψ = ∇_v f`). -/
lemma VPBounds.integral_f_smul_score (hb : VPBounds ω f t c' C) (hc : 0 < c') (x : Pos) :
    ∫ v : Pos, f t (x, v) • score f t (x, v) = 0 := by
  set g : Pos → ℝ := fun v => f t (x, v) with hg
  set L : Pos → ℝ := fun v => Real.log (f t (x, v)) with hL
  have hLd : Differentiable ℝ L := hb.differentiable_logf_slice x
  have hgd : ∀ v, HasFDerivAt g (g v • fderiv ℝ L v) v := by
    intro v
    have := (hLd v).hasFDerivAt.exp
    have e : (fun v => Real.exp (L v)) = g := by
      funext v; simp only [hL, hg]; exact (hb.f_eq_exp _).symm
    rw [e] at this
    simpa [hg, hL, ← hb.f_eq_exp] using this
  have hinner : ∀ v (h : Pos), inner ℝ h (f t (x, v) • score f t (x, v)) = fderiv ℝ g v h := by
    intro v h
    rw [(hgd v).fderiv, inner_smul_right, score_eq_toDual_symm, real_inner_comm, InnerProductSpace.toDual_symm_apply]
    rfl
  have hI := hb.integrable_f_score hc x
  have hint0 : ∀ h : Pos, Integrable (fun v : Pos => fderiv ℝ g v h) := fun h => by
    have := (innerSL ℝ h).integrable_comp hI
    refine this.congr (Filter.Eventually.of_forall fun v => ?_)
    simpa [inner_smul_right] using hinner v h
  have hzero : ∀ h : Pos, ∫ v, fderiv ℝ g v h = 0 := by
    intro h
    have := integral_bilinear_fderiv_right_eq_neg_left_of_integrable (μ := (volume : Measure Pos))
      (f := fun _ : Pos => (1 : ℝ)) (g := g) (v := h) (B := ContinuousLinearMap.mul ℝ ℝ)
      (by simp) ?_ ?_ (fun _ _ => differentiableAt_const _) (fun _ _ => (hgd _).differentiableAt)
    · simpa using this
    · simpa using hint0 h
    · simpa using hb.integrable_f_slice hc x
  apply ext_inner_left ℝ
  intro h
  rw [inner_zero_right, ← integral_inner hI, ← hzero h]
  exact integral_congr_ae (Filter.Eventually.of_forall fun v => hinner v h)

/-- `∫ f_t ψ_t · B(x) dz = 0` for bounded measurable `B`. -/
lemma VPBounds.integral_f_inner_score (hb : VPBounds ω f t c' C) (hc : 0 < c') {B : Pos → Pos}
    (hBm : Measurable B) {M : ℝ} (hM : ∀ x, ‖B x‖ ≤ M) :
    ∫ z : Phase, f t z * inner ℝ (score f t z) (B z.1) = 0 := by
  have hint : Integrable (fun z : Phase => f t z * inner ℝ (score f t z) (B z.1)) := by
    refine Integrable.mono' (hb.integrable_f.const_mul (C * M)) ?_
      (Filter.Eventually.of_forall fun z => ?_)
    · have h1 : Continuous (f t) := hb.continuous_f
      have h2 : Continuous (score f t) := hb.continuous_score
      have h3 : Measurable (fun z : Phase => B z.1) := hBm.comp measurable_fst
      exact (h1.measurable.mul (Measurable.inner h2.measurable h3)).aestronglyMeasurable
    · rw [norm_mul, Real.norm_eq_abs, abs_of_pos (hb.pos _)]
      calc f t z * ‖inner ℝ (score f t z) (B z.1)‖ ≤ f t z * (C * M) := by
            refine mul_le_mul_of_nonneg_left ?_ (hb.pos _).le
            refine (norm_inner_le_norm _ _).trans ?_
            exact mul_le_mul (hb.norm_score_le z) (hM _) (norm_nonneg _) hb.C_pos.le
        _ = _ := by ring
  rw [Measure.volume_eq_prod, integral_prod _ (by simpa [Measure.volume_eq_prod] using hint)]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
  have := integral_inner (𝕜 := ℝ) (hb.integrable_f_score hc x) (B x)
  simp only [Pi.zero_apply]
  calc ∫ v : Pos, f t (x, v) * inner ℝ (score f t (x, v)) (B x)
      = ∫ v : Pos, inner ℝ (B x) (f t (x, v) • score f t (x, v)) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
        simp [inner_smul_right, real_inner_comm]
    _ = 0 := by rw [this, hb.integral_f_smul_score hc x]; simp

/-- Integrals against `μ_t = f_t dz` are integrals against `f_t`. -/
lemma integral_vlasovMeasure_eq_smul (hb : VPBounds ω f t c' C) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : Phase → E) :
    ∫ z, g z ∂(vlasovMeasure f t) = ∫ z, f t z • g z := by
  unfold vlasovMeasure
  rw [integral_withDensity_eq_integral_toReal_smul]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [ENNReal.toReal_ofReal (hb.pos z).le]
  · exact ENNReal.measurable_ofReal.comp hb.continuous_f.measurable
  · exact Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

/-- Integration of a function of `x` against `f_t`: `∫ f_t G(x) dz = ∫ ρ_t G dx`. -/
lemma integral_f_mul_fst {G : Pos → ℝ}
    (hG : Integrable (fun z : Phase => f t z * G z.1)) :
    ∫ z : Phase, f t z * G z.1 = ∫ y, spatialDensity f t y * G y := by
  rw [Measure.volume_eq_prod, integral_prod _ (by simpa [Measure.volume_eq_prod] using hG)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [spatialDensity]
  rw [integral_mul_const]


/-- rev4 R4.2.3 (A.S2.4): `Π₂ h^Q_t (z) = ψ_t(z) · (Q * ρ_t)(x)` for `ψ_t = ∇_v log f_t`. -/
theorem projSecond_hQ_score {ω c' C : ℝ} {f : ℝ → Phase → ℝ} {t : ℝ} (hb : VPBounds ω f t c' C)
    (hc : 0 < c') {Q : Pos → Pos} (hQodd : ∀ x, Q (-x) = -Q x) (hQm : Measurable Q)
    (hQb : ∃ CQ : ℝ, ∀ x, ‖Q x‖ ≤ CQ) (z : Phase) :
    projSecond (vlasovMeasure f t) (hQ (score f t) Q) z =
      inner ℝ (score f t z) (∫ y, spatialDensity f t y • Q (z.1 - y)) := by
  obtain ⟨CQ, hCQ⟩ := hQb
  have hBm : Measurable (fun y : Pos => Q (z.1 - y)) := hQm.comp (measurable_const.sub measurable_id)
  have hQm' : Measurable (fun w : Phase => Q (z.1 - w.1)) :=
    hBm.comp measurable_fst
  have hmeas : ∀ (a : Phase → Pos), Continuous a → AEStronglyMeasurable
      (fun w : Phase => f t w * inner ℝ (a w) (Q (z.1 - w.1))) volume := fun a ha =>
    (hb.continuous_f.measurable.mul (Measurable.inner ha.measurable hQm')).aestronglyMeasurable
  have hI1 : Integrable (fun w : Phase => f t w * inner ℝ (score f t z) (Q (z.1 - w.1))) := by
    refine Integrable.mono' (hb.integrable_f.const_mul (C * CQ)) (hmeas (fun _ => score f t z) continuous_const)
      (Filter.Eventually.of_forall fun w => ?_)
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (hb.pos _)]
    calc f t w * ‖inner ℝ (score f t z) (Q (z.1 - w.1))‖ ≤ f t w * (C * CQ) := by
          refine mul_le_mul_of_nonneg_left ?_ (hb.pos _).le
          refine (norm_inner_le_norm _ _).trans ?_
          exact mul_le_mul (hb.norm_score_le z) (hCQ _) (norm_nonneg _) hb.C_pos.le
      _ = _ := by ring
  have hI2 : Integrable (fun w : Phase => f t w * inner ℝ (score f t w) (Q (z.1 - w.1))) := by
    refine Integrable.mono' (hb.integrable_f.const_mul (C * CQ)) (hmeas _ hb.continuous_score)
      (Filter.Eventually.of_forall fun w => ?_)
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (hb.pos _)]
    calc f t w * ‖inner ℝ (score f t w) (Q (z.1 - w.1))‖ ≤ f t w * (C * CQ) := by
          refine mul_le_mul_of_nonneg_left ?_ (hb.pos _).le
          refine (norm_inner_le_norm _ _).trans ?_
          exact mul_le_mul (hb.norm_score_le w) (hCQ _) (norm_nonneg _) hb.C_pos.le
      _ = _ := by ring
  unfold projSecond hQ
  rw [integral_vlasovMeasure_eq_smul hb]
  simp only [smul_eq_mul, inner_sub_left, mul_sub]
  rw [integral_sub hI1 hI2]
  rw [hb.integral_f_inner_score hc hBm (M := CQ) (fun y => hCQ _), sub_zero]
  rw [integral_f_mul_fst (f := f) (t := t) (G := fun y => inner ℝ (score f t z) (Q (z.1 - y))) hI1]
  rw [← integral_inner (𝕜 := ℝ)]
  · simp [inner_smul_right]
  · refine Integrable.mono' (hb.integrable_rho.norm.mul_const CQ) ?_
      (Filter.Eventually.of_forall fun y => ?_)
    · exact (hb.continuous_rho hc).aestronglyMeasurable.smul hBm.aestronglyMeasurable
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hb.rho_nonneg y)]
      exact mul_le_mul_of_nonneg_left (hCQ _) (hb.rho_nonneg y)

/-- rev4 R4.2.3 (A.S2.4): `Π₁ h^Q_t = Π₂ h^Q_t` (symmetry of `h^Q` for odd `Q`). -/
theorem projFirst_hQ_eq_projSecond {ψ : Phase → Pos} {Q : Pos → Pos} (μ : Measure Phase)
    (hQodd : ∀ x, Q (-x) = -Q x) (z : Phase) :
    projFirst μ (hQ ψ Q) z = projSecond μ (hQ ψ Q) z := by
  unfold projFirst projSecond
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only [hQ]
  have : Q (w.1 - z.1) = - Q (z.1 - w.1) := by rw [← hQodd, neg_sub]
  rw [this, ← neg_sub (ψ z) (ψ w), inner_neg_left, inner_neg_right, neg_neg]

/-- rev4 R4.2.3 (A.S2.4): `Π₁ Π₂ h^Q_t = 0` for `ψ_t = ∇_v log f_t`. -/
theorem projFirst_projSecond_hQ_score {ω c' C : ℝ} {f : ℝ → Phase → ℝ} {t : ℝ}
    (hb : VPBounds ω f t c' C) (hc : 0 < c') {Q : Pos → Pos} (hQodd : ∀ x, Q (-x) = -Q x)
    (hQm : Measurable Q) (hQb : ∃ CQ : ℝ, ∀ x, ‖Q x‖ ≤ CQ) :
    ∫ w, projSecond (vlasovMeasure f t) (hQ (score f t) Q) w ∂(vlasovMeasure f t) = 0 := by
  obtain ⟨CQ, hCQ⟩ := hQb
  set A : Pos → Pos := fun x => ∫ y, spatialDensity f t y • Q (x - y) with hA
  have hAm : Measurable A := by
    have hm : StronglyMeasurable (fun p : Pos × Pos => spatialDensity f t p.2 • Q (p.1 - p.2)) := by
      refine Measurable.stronglyMeasurable ?_
      exact ((hb.continuous_rho hc).measurable.comp measurable_snd).smul
        (hQm.comp (measurable_fst.sub measurable_snd))
    exact (hm.integral_prod_right' (ν := (volume : Measure Pos))).measurable
  have hAb : ∀ x, ‖A x‖ ≤ CQ * ∫ y, spatialDensity f t y := by
    intro x
    have hi : Integrable (fun y => spatialDensity f t y * CQ) := hb.integrable_rho.mul_const CQ
    refine (norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall fun y => ?_)).trans ?_
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hb.rho_nonneg y)]
      exact mul_le_mul_of_nonneg_left (hCQ _) (hb.rho_nonneg y)
    · rw [integral_mul_const]; linarith
  have h1 : ∀ w, projSecond (vlasovMeasure f t) (hQ (score f t) Q) w =
      inner ℝ (score f t w) (A w.1) := fun w => projSecond_hQ_score hb hc hQodd hQm ⟨CQ, hCQ⟩ w
  simp_rw [h1]
  rw [integral_vlasovMeasure_eq_smul hb]
  simpa using hb.integral_f_inner_score hc hAm hAb


end

end CoulombCutoff
