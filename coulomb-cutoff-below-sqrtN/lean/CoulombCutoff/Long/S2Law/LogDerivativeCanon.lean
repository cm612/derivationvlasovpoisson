module

public import CoulombCutoff.Long.S2Law.PropLog
public import CoulombCutoff.Long.S2Law.VPBoundsLong
public import CoulombCutoff.Long.S2Law.Conventions
public import CoulombCutoff.Short.S2Log.Centring
public import CoulombCutoff.Short.S4Average.Pairs
public import CoulombCutoff.Infra.Potential.CutoffError
public import CoulombCutoff.Short.S2Log.Centred
public import CoulombCutoff.Long.S2Law.LogDerivativeAux

/-!
# Auxiliary lemmas for `UQ_eq_explicit` and `canonical_decomposition` (rev3 `eq:U`, `eq:canonical`)

A weak form of the Stage A centring lemmas (`Short/S2Log/Centring.lean`) for the reference
density `g_t`, which has only polynomial velocity decay (so `VPBounds` does not apply): `GoodRef`
collects what the proofs need (`g_t > 0`, `C²`, integrable of unit mass, integrable `v`-slices,
bounded score).  Main declarations: `GoodRef`, `GoodRef.UQ_eq_explicit`,
`GoodRef.UQ_integral_snd`, `GoodRef.UQ_integral_fst`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set

/-- The hypotheses on `g_t` (fixed `t`) under which the Stage A centring of the score holds. -/
structure GoodRef (g : ℝ → Phase → ℝ) (t B : ℝ) : Prop where
  /-- `g_t > 0`. -/
  pos : ∀ z, 0 < g t z
  /-- `g_t ∈ C²`. -/
  contDiff : ContDiff ℝ 2 (g t)
  /-- `g_t` is integrable. -/
  integrable : Integrable (g t)
  /-- `∫ g_t = 1`. -/
  integral_eq_one : ∫ z, g t z = 1
  /-- The `v`-slices are integrable. -/
  slice : ∀ x, Integrable (fun v : Pos => g t (x, v))
  /-- `|ψ_t| ≤ B`. -/
  score_le : ∀ z, ‖score g t z‖ ≤ B

namespace GoodRef

variable {g : ℝ → Phase → ℝ} {t B : ℝ}

lemma continuous_g (hb : GoodRef g t B) : Continuous (g t) := hb.contDiff.continuous

lemma logContDiff (hb : GoodRef g t B) : ContDiff ℝ 2 (fun z => Real.log (g t z)) :=
  hb.contDiff.log fun z => (hb.pos z).ne'

lemma B_nonneg (hb : GoodRef g t B) : 0 ≤ B :=
  (norm_nonneg _).trans (hb.score_le 0)

lemma fderiv_logslice (hb : GoodRef g t B) (x v : Pos) :
    fderiv ℝ (fun v : Pos => Real.log (g t (x, v))) v =
      (fderiv ℝ (fun z => Real.log (g t z)) (x, v)).comp (ContinuousLinearMap.inr ℝ Pos Pos) := by
  have hd : DifferentiableAt ℝ (fun z => Real.log (g t z)) (x, v) :=
    (hb.logContDiff.differentiable (by norm_num)) (x, v)
  have := hd.hasFDerivAt.comp v ((hasFDerivAt_const x v).prodMk (hasFDerivAt_id v))
  exact this.fderiv

lemma differentiable_logslice (hb : GoodRef g t B) (x : Pos) :
    Differentiable ℝ (fun v : Pos => Real.log (g t (x, v))) := fun v =>
  ((hb.logContDiff.differentiable (by norm_num)) (x, v)).comp v
    ((differentiableAt_const x).prodMk differentiableAt_id)

lemma continuous_score (hb : GoodRef g t B) : Continuous (score g t) := by
  have h1 : Continuous (fun z : Phase => fderiv ℝ (fun z => Real.log (g t z)) z) :=
    hb.logContDiff.continuous_fderiv (by norm_num)
  have h2 : Continuous (fun z : Phase => (fderiv ℝ (fun z => Real.log (g t z)) z).comp
      (ContinuousLinearMap.inr ℝ Pos Pos)) := h1.clm_comp continuous_const
  have : score g t = fun z => (InnerProductSpace.toDual ℝ Pos).symm
      ((fderiv ℝ (fun z => Real.log (g t z)) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) := by
    funext ⟨x, v⟩
    rw [score_eq_toDual_symm, hb.fderiv_logslice]
  rw [this]
  exact (InnerProductSpace.toDual ℝ Pos).symm.continuous.comp h2

lemma integrable_g_score (hb : GoodRef g t B) (x : Pos) :
    Integrable (fun v : Pos => g t (x, v) • score g t (x, v)) := by
  refine Integrable.mono' ((hb.slice x).const_mul B) ?_ (Filter.Eventually.of_forall fun v => ?_)
  · exact ((hb.continuous_g.comp (Continuous.prodMk_right x)).smul
      (hb.continuous_score.comp (Continuous.prodMk_right x))).aestronglyMeasurable
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hb.pos _)]
    calc _ ≤ g t (x, v) * B := mul_le_mul_of_nonneg_left (hb.score_le _) (hb.pos _).le
      _ = _ := by ring

lemma integral_g_smul_score (hb : GoodRef g t B) (x : Pos) :
    ∫ v : Pos, g t (x, v) • score g t (x, v) = 0 := by
  set h : Pos → ℝ := fun v => g t (x, v) with hg
  set L : Pos → ℝ := fun v => Real.log (g t (x, v)) with hL
  have hLd : Differentiable ℝ L := hb.differentiable_logslice x
  have hgd : ∀ v, HasFDerivAt h (h v • fderiv ℝ L v) v := by
    intro v
    have := (hLd v).hasFDerivAt.exp
    have e : (fun v => Real.exp (L v)) = h := by
      funext v; simp only [hL, hg]; exact Real.exp_log (hb.pos _)
    rw [e] at this
    simpa [hg, hL, Real.exp_log (hb.pos _)] using this
  have hinner : ∀ v (k : Pos), inner ℝ k (g t (x, v) • score g t (x, v)) = fderiv ℝ h v k := by
    intro v k
    rw [(hgd v).fderiv, inner_smul_right, score_eq_toDual_symm, real_inner_comm,
      InnerProductSpace.toDual_symm_apply]
    rfl
  have hI := hb.integrable_g_score x
  have hint0 : ∀ k : Pos, Integrable (fun v : Pos => fderiv ℝ h v k) := fun k => by
    have := (innerSL ℝ k).integrable_comp hI
    refine this.congr (Filter.Eventually.of_forall fun v => ?_)
    simpa [inner_smul_right] using hinner v k
  have hzero : ∀ k : Pos, ∫ v, fderiv ℝ h v k = 0 := by
    intro k
    have := integral_bilinear_fderiv_right_eq_neg_left_of_integrable (μ := (volume : Measure Pos))
      (f := fun _ : Pos => (1 : ℝ)) (g := h) (v := k) (B := ContinuousLinearMap.mul ℝ ℝ)
      (by simp) ?_ ?_ (fun _ _ => differentiableAt_const _) (fun _ _ => (hgd _).differentiableAt)
    · simpa using this
    · simpa using hint0 k
    · simpa using hb.slice x
  apply ext_inner_left ℝ
  intro k
  rw [inner_zero_right, ← integral_inner hI, ← hzero k]
  exact integral_congr_ae (Filter.Eventually.of_forall fun v => hinner v k)

lemma integral_g_inner_score (hb : GoodRef g t B) {Bf : Pos → Pos}
    (hBm : Measurable Bf) {M : ℝ} (hM : ∀ x, ‖Bf x‖ ≤ M) :
    ∫ z : Phase, g t z * inner ℝ (score g t z) (Bf z.1) = 0 := by
  have hint : Integrable (fun z : Phase => g t z * inner ℝ (score g t z) (Bf z.1)) := by
    refine Integrable.mono' (hb.integrable.const_mul (B * M)) ?_
      (Filter.Eventually.of_forall fun z => ?_)
    · have h3 : Measurable (fun z : Phase => Bf z.1) := hBm.comp measurable_fst
      exact (hb.continuous_g.measurable.mul
        (Measurable.inner hb.continuous_score.measurable h3)).aestronglyMeasurable
    · rw [norm_mul, Real.norm_eq_abs, abs_of_pos (hb.pos _)]
      calc g t z * ‖inner ℝ (score g t z) (Bf z.1)‖ ≤ g t z * (B * M) := by
            refine mul_le_mul_of_nonneg_left ?_ (hb.pos _).le
            refine (norm_inner_le_norm _ _).trans ?_
            exact mul_le_mul (hb.score_le z) (hM _) (norm_nonneg _) hb.B_nonneg
        _ = _ := by ring
  rw [Measure.volume_eq_prod, integral_prod _ (by simpa [Measure.volume_eq_prod] using hint)]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
  have := integral_inner (𝕜 := ℝ) (hb.integrable_g_score x) (Bf x)
  simp only [Pi.zero_apply]
  calc ∫ v : Pos, g t (x, v) * inner ℝ (score g t (x, v)) (Bf x)
      = ∫ v : Pos, inner ℝ (Bf x) (g t (x, v) • score g t (x, v)) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
        simp [inner_smul_right, real_inner_comm]
    _ = 0 := by rw [this, hb.integral_g_smul_score x]; simp

lemma integral_vlasovMeasure (hb : GoodRef g t B) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (k : Phase → E) :
    ∫ z, k z ∂(vlasovMeasure g t) = ∫ z, g t z • k z := by
  unfold vlasovMeasure
  rw [integral_withDensity_eq_integral_toReal_smul]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [ENNReal.toReal_ofReal (hb.pos z).le]
  · exact ENNReal.measurable_ofReal.comp hb.continuous_g.measurable
  · exact Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

lemma isProbabilityMeasure (hb : GoodRef g t B) : IsProbabilityMeasure (vlasovMeasure g t) := by
  refine ⟨?_⟩
  unfold vlasovMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hb.integrable (Filter.Eventually.of_forall fun z =>
      (hb.pos z).le), hb.integral_eq_one]
  simp

lemma measurable_rho (hb : GoodRef g t B) : Measurable (spatialDensity g t) := by
  have : StronglyMeasurable (fun x : Pos => ∫ v : Pos, (fun p : Phase => g t p) (x, v)) :=
    hb.continuous_g.measurable.stronglyMeasurable.integral_prod_right'
  exact this.measurable

lemma integrable_rho (hb : GoodRef g t B) : Integrable (spatialDensity g t) :=
  hb.integrable.integral_prod_left

lemma rho_nonneg (hb : GoodRef g t B) (x : Pos) : 0 ≤ spatialDensity g t x :=
  integral_nonneg fun _ => (hb.pos _).le

lemma integral_rho (hb : GoodRef g t B) : ∫ x, spatialDensity g t x = 1 := by
  rw [← hb.integral_eq_one, Measure.volume_eq_prod,
    integral_prod _ (by simpa [Measure.volume_eq_prod] using hb.integrable)]
  rfl

/-- `Π₂ h^Q_t (z) = ψ_t(z) · (Q * ρ_t)(x)` (Stage A, R4.2.3, for `g_t`). -/
theorem projSecond_hQ_score (hb : GoodRef g t B) {Q : Pos → Pos} (hQm : Measurable Q)
    (hQb : ∃ CQ : ℝ, ∀ x, ‖Q x‖ ≤ CQ) (z : Phase) :
    projSecond (vlasovMeasure g t) (hQ (score g t) Q) z =
      inner ℝ (score g t z) (∫ y, spatialDensity g t y • Q (z.1 - y)) := by
  obtain ⟨CQ, hCQ⟩ := hQb
  have hBm : Measurable (fun y : Pos => Q (z.1 - y)) :=
    hQm.comp (measurable_const.sub measurable_id)
  have hQm' : Measurable (fun w : Phase => Q (z.1 - w.1)) := hBm.comp measurable_fst
  have hmeas : ∀ (a : Phase → Pos), Continuous a → AEStronglyMeasurable
      (fun w : Phase => g t w * inner ℝ (a w) (Q (z.1 - w.1))) volume := fun a ha =>
    (hb.continuous_g.measurable.mul (Measurable.inner ha.measurable hQm')).aestronglyMeasurable
  have hI1 : Integrable (fun w : Phase => g t w * inner ℝ (score g t z) (Q (z.1 - w.1))) := by
    refine Integrable.mono' (hb.integrable.const_mul (B * CQ))
      (hmeas (fun _ => score g t z) continuous_const) (Filter.Eventually.of_forall fun w => ?_)
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (hb.pos _)]
    calc g t w * ‖inner ℝ (score g t z) (Q (z.1 - w.1))‖ ≤ g t w * (B * CQ) := by
          refine mul_le_mul_of_nonneg_left ?_ (hb.pos _).le
          refine (norm_inner_le_norm _ _).trans ?_
          exact mul_le_mul (hb.score_le z) (hCQ _) (norm_nonneg _) hb.B_nonneg
      _ = _ := by ring
  have hI2 : Integrable (fun w : Phase => g t w * inner ℝ (score g t w) (Q (z.1 - w.1))) := by
    refine Integrable.mono' (hb.integrable.const_mul (B * CQ)) (hmeas _ hb.continuous_score)
      (Filter.Eventually.of_forall fun w => ?_)
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (hb.pos _)]
    calc g t w * ‖inner ℝ (score g t w) (Q (z.1 - w.1))‖ ≤ g t w * (B * CQ) := by
          refine mul_le_mul_of_nonneg_left ?_ (hb.pos _).le
          refine (norm_inner_le_norm _ _).trans ?_
          exact mul_le_mul (hb.score_le w) (hCQ _) (norm_nonneg _) hb.B_nonneg
      _ = _ := by ring
  unfold projSecond hQ
  rw [hb.integral_vlasovMeasure]
  simp only [smul_eq_mul, inner_sub_left, mul_sub]
  rw [integral_sub hI1 hI2]
  rw [hb.integral_g_inner_score hBm (M := CQ) (fun y => hCQ _), sub_zero]
  rw [integral_f_mul_fst (f := g) (t := t) (G := fun y => inner ℝ (score g t z) (Q (z.1 - y))) hI1]
  rw [← integral_inner (𝕜 := ℝ)]
  · simp [inner_smul_right]
  · refine Integrable.mono' (hb.integrable_rho.norm.mul_const CQ) ?_
      (Filter.Eventually.of_forall fun y => ?_)
    · exact hb.measurable_rho.aestronglyMeasurable.smul hBm.aestronglyMeasurable
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hb.rho_nonneg y)]
      exact mul_le_mul_of_nonneg_left (hCQ _) (hb.rho_nonneg y)

/-- `Π₁ Π₂ h^Q_t = 0` (Stage A, R4.2.3, for `g_t`). -/
theorem projFirst_projSecond_hQ_score (hb : GoodRef g t B) {Q : Pos → Pos}
    (hQm : Measurable Q) (hQb : ∃ CQ : ℝ, ∀ x, ‖Q x‖ ≤ CQ) :
    ∫ w, projSecond (vlasovMeasure g t) (hQ (score g t) Q) w ∂(vlasovMeasure g t) = 0 := by
  obtain ⟨CQ, hCQ⟩ := hQb
  set A : Pos → Pos := fun x => ∫ y, spatialDensity g t y • Q (x - y) with hA
  have hAm : Measurable A := by
    have hm : StronglyMeasurable (fun p : Pos × Pos => spatialDensity g t p.2 • Q (p.1 - p.2)) := by
      refine Measurable.stronglyMeasurable ?_
      exact (hb.measurable_rho.comp measurable_snd).smul
        (hQm.comp (measurable_fst.sub measurable_snd))
    exact (hm.integral_prod_right' (ν := (volume : Measure Pos))).measurable
  have hAb : ∀ x, ‖A x‖ ≤ CQ * ∫ y, spatialDensity g t y := by
    intro x
    have hi : Integrable (fun y => spatialDensity g t y * CQ) := hb.integrable_rho.mul_const CQ
    refine (norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall fun y => ?_)).trans ?_
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hb.rho_nonneg y)]
      exact mul_le_mul_of_nonneg_left (hCQ _) (hb.rho_nonneg y)
    · rw [integral_mul_const]; linarith
  have h1 : ∀ w, projSecond (vlasovMeasure g t) (hQ (score g t) Q) w =
      inner ℝ (score g t w) (A w.1) := fun w => hb.projSecond_hQ_score hQm ⟨CQ, hCQ⟩ w
  simp_rw [h1]
  rw [hb.integral_vlasovMeasure]
  simpa using hb.integral_g_inner_score hAm hAb

/-- `eq:U` for `g_t`: the doubly centred `UQ` is the explicit kernel (`kernelField` spelled out
as `∫ y, ρ_{g_t}(y) • Q (x - y)`). -/
theorem UQ_eq_explicit (hb : GoodRef g t B) {Q : Pos → Pos} (hQm : Measurable Q)
    (hQb : ∃ CQ : ℝ, ∀ x, ‖Q x‖ ≤ CQ) (hQo : ∀ x, Q (-x) = -Q x) (z z' : Phase) :
    UQ (vlasovMeasure g t) (score g t) Q z z' =
      inner ℝ (score g t z - score g t z') (Q (z.1 - z'.1)) -
        inner ℝ (score g t z) (∫ y, spatialDensity g t y • Q (z.1 - y)) -
        inner ℝ (score g t z') (∫ y, spatialDensity g t y • Q (z'.1 - y)) := by
  unfold UQ
  rw [projFirst_hQ_eq_projSecond _ hQo, hb.projSecond_hQ_score hQm hQb,
    hb.projSecond_hQ_score hQm hQb, hb.projFirst_projSecond_hQ_score hQm hQb]
  unfold hQ
  ring

/-- Mean zero of `UQ` in the second argument. -/
theorem UQ_integral_snd (hb : GoodRef g t B) {Q : Pos → Pos} (hQm : Measurable Q)
    (hQb : ∃ CQ : ℝ, ∀ x, ‖Q x‖ ≤ CQ) (z : Phase) :
    ∫ z', UQ (vlasovMeasure g t) (score g t) Q z z' ∂(vlasovMeasure g t) = 0 := by
  obtain ⟨CQ, hCQ⟩ := hQb
  have := hb.isProbabilityMeasure
  exact UQ_integral_second _ _ _ hb.continuous_score.measurable hb.score_le hQm hCQ z

/-- Mean zero of `UQ` in the first argument (`UQ` is symmetric for odd `Q`). -/
theorem UQ_integral_fst (hb : GoodRef g t B) {Q : Pos → Pos} (hQm : Measurable Q)
    (hQb : ∃ CQ : ℝ, ∀ x, ‖Q x‖ ≤ CQ) (hQo : ∀ x, Q (-x) = -Q x) (z : Phase) :
    ∫ z', UQ (vlasovMeasure g t) (score g t) Q z' z ∂(vlasovMeasure g t) = 0 := by
  simp_rw [UQ_symm _ _ _ hQo _ z]
  exact hb.UQ_integral_snd hQm hQb z

end GoodRef

/-- A cutoff kernel is dominated by the Coulomb kernel: `‖Kε z‖ ≤ (1 + C₀) ‖K_1 z‖`. -/
theorem cutoffKernel_norm_le_coulomb {ω ε C₀ : ℝ} {Kε : Pos → Pos} (hω : |ω| = 1)
    (_hε : 0 < ε) (hC₀ : 0 ≤ C₀) (hK : IsCutoffKernel ω ε C₀ Kε) (z : Pos) :
    ‖Kε z‖ ≤ (1 + C₀) * ‖coulombKernel 1 z‖ := by
  rw [norm_coulombKernel_eq, abs_one, one_mul]
  by_cases hz : ε ≤ ‖z‖
  · rw [hK.eq_outside z hz, norm_coulombKernel_eq, hω, one_mul]
    have : 0 ≤ ‖z‖ ^ (-(2 : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
    nlinarith
  · push Not at hz
    by_cases h0 : z = 0
    · subst h0; simp [hK.apply_zero]
    · have hn : 0 < ‖z‖ := norm_pos_iff.mpr h0
      have h1 := hK.norm_le z
      have h2 : C₀ * (ε ^ 3)⁻¹ * ‖z‖ ≤ C₀ * ‖z‖ ^ (-(2 : ℝ)) := by
        have e : ‖z‖ ^ (-(2 : ℝ)) = (‖z‖ ^ 3)⁻¹ * ‖z‖ := by
          rw [Real.rpow_neg hn.le, Real.rpow_two]; field_simp
        rw [e, ← mul_assoc]
        have : (ε ^ 3)⁻¹ ≤ (‖z‖ ^ 3)⁻¹ := by
          apply inv_anti₀ (by positivity); gcongr
        gcongr
      have : 0 ≤ ‖z‖ ^ (-(2 : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
      nlinarith

/-- `‖Kε ∗ h‖∞ ≤ (1 + C₀)(4π ‖h‖∞ + ‖h‖₁)` for a cutoff kernel. -/
theorem norm_cutoffConv_le {ω ε C₀ : ℝ} {Kε : Pos → Pos} (hω : |ω| = 1)
    (hε : 0 < ε) (hC₀ : 0 ≤ C₀) (hK : IsCutoffKernel ω ε C₀ Kε) {h : Pos → ℝ} {R : ℝ}
    (hint : Integrable h) (hR : ∀ x, |h x| ≤ R) (x : Pos) :
    ‖cutoffConv Kε h x‖ ≤ (1 + C₀) * (4 * Real.pi * R + ∫ y, |h y|) := by
  have hpt : ∀ y, ‖h y • Kε (x - y)‖ ≤ (1 + C₀) * (R * (‖coulombKernel 1 (x - y)‖ *
      (Metric.ball x 1).indicator 1 y) + |h y|) := by
    intro y
    have h1 := aux_pointwise 1 hR one_pos x y
    rw [norm_smul, Real.norm_eq_abs] at h1 ⊢
    have h2 := hK.norm_le
    have h3 := cutoffKernel_norm_le_coulomb hω hε hC₀ hK (x - y)
    calc |h y| * ‖Kε (x - y)‖ ≤ |h y| * ((1 + C₀) * ‖coulombKernel 1 (x - y)‖) :=
          mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      _ = (1 + C₀) * (|h y| * ‖coulombKernel 1 (x - y)‖) := by ring
      _ ≤ _ := by
          gcongr
          simpa using h1
  have hnear := aux_near_int 1 one_pos x
  have hb : Integrable (fun y => (1 + C₀) * (R * (‖coulombKernel 1 (x - y)‖ *
      (Metric.ball x 1).indicator 1 y) + |h y|)) :=
    ((hnear.const_mul R).add hint.abs).const_mul _
  have hi : Integrable (fun y => h y • Kε (x - y)) := by
    refine Integrable.mono' hb ?_ (Filter.Eventually.of_forall hpt)
    exact hint.aestronglyMeasurable.smul
      ((hK.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
  unfold cutoffConv
  calc ‖∫ y, h y • Kε (x - y)‖ ≤ ∫ y, ‖h y • Kε (x - y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, (1 + C₀) * (R * (‖coulombKernel 1 (x - y)‖ *
        (Metric.ball x 1).indicator 1 y) + |h y|) := integral_mono hi.norm hb hpt
    _ = _ := by
        rw [integral_const_mul, integral_add (hnear.const_mul R) hint.abs, integral_const_mul,
          aux_near_integral 1 one_pos x]
        simp only [abs_one, mul_one]
        ring_nf

/-- Facts on `g_t` and on the spatial densities of `g_t` and `f_t`, with constants chosen before
`f, φ, N, t` (rev3 R3.2.2, `eq:score`, and the bounds on `f`). -/
theorem refDensity_setup {ω T β c κ : ℝ} {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ}
    {ϕ : Phase → ℝ} {Cg : ℝ} (hD : LongData ω T β c κ W n fin ϕ Cg) :
    ∃ Cs Cd Cρ L : ℝ, ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase,
      LongSolution ω T β c fin f φ → ∀ N : ℕ, 2 ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T,
      GoodRef (referenceDensity ϕ Cg W fin φ N) t (Cs * (N : ℝ)) ∧
      (∀ x, |spatialDensity (referenceDensity ϕ Cg W fin φ N) t x - spatialDensity f t x| ≤
        Cd * (N : ℝ)⁻¹) ∧
      Integrable (fun x => spatialDensity (referenceDensity ϕ Cg W fin φ N) t x -
        spatialDensity f t x) ∧
      (∫ x, |spatialDensity (referenceDensity ϕ Cg W fin φ N) t x - spatialDensity f t x| ≤
        Cd * (N : ℝ)⁻¹) ∧
      (∀ x, |spatialDensity f t x| ≤ Cρ) ∧ Integrable (spatialDensity f t) ∧
      (∀ x y, |spatialDensity f t x - spatialDensity f t y| ≤ L * ‖x - y‖) := by
  have hω : ω = 1 ∨ ω = -1 := by simpa using hD.sign
  obtain ⟨Cb, Cσb, Csα, hb⟩ := referenceDensity_bounds hD.sign hD.time_pos hD.datum hD.mollifier
    hD.mollifierConstant
  obtain ⟨C1, α, hV⟩ := vp_bounds_long ω hD.sign T hD.time_pos W n fin hD.datum
  obtain ⟨CE, hCE⟩ := vpLong_field_uniform hω T hD.datum
  obtain ⟨Cf, K₀, Cρ, hCf0, hK₀0, hCρ0, hz⟩ := vpLong_zeroth_order hω hD.time_pos hD.datum CE
  have hIvi := vpLong_integrable_angleBr_rpow_neg hD.datum.n_gt
  set Iv := ∫ v : Pos, angleBr v ^ (-n) with hIv
  have hIv0 : 0 ≤ Iv := integral_nonneg fun v => Real.rpow_nonneg (Real.sqrt_nonneg _) _
  refine ⟨Cσb 1, Cb * K₀ * Iv + Cb, Cρ, Real.toNNReal C1, ?_⟩
  intro f φ hS N hN t ht
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N))
  have hNi0 : 0 ≤ (N : ℝ)⁻¹ := by positivity
  have htT : t ∈ Set.Icc (-(T + 1)) (T + 1) := ⟨by linarith [ht.1, hD.time_pos], by linarith [ht.2]⟩
  have htT' : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2, hD.time_pos]⟩
  obtain ⟨-, hfW, hWdec, hslf, hρf, hρfint, -, hWint, hW1⟩ :=
    hz f φ hS.solution hS.initial hS.characteristic (hCE f hS.solution hS.initial) t htT
  obtain ⟨-, -, h3⟩ := hb f hS.solution hS.initial φ hS.characteristic N hN
  obtain ⟨hC2, hpos, hone, -, hcmp, hdiff, -, hsc, -⟩ := h3 t htT'
  set g := referenceDensity ϕ Cg W fin φ N with hg
  have hWpos : ∀ z, 0 < transportedWeight W φ t z := fun z => hD.datum.W_pos _
  have hCb : 0 ≤ Cb := by
    by_contra h
    have h0 := (hcmp 0).1
    have hnn : 0 ≤ f t 0 + (N : ℝ)⁻¹ * transportedWeight W φ t 0 :=
      add_nonneg (hS.solution.nonneg _ _) (mul_nonneg hNi0 (hWpos _).le)
    have := mul_nonpos_of_nonpos_of_nonneg (not_le.1 h).le hnn
    linarith [hpos 0]
  have hgint : Integrable (g t) := by
    by_contra h
    rw [integral_undef h] at hone
    exact zero_ne_one hone
  have hWb : ∀ z : Phase, transportedWeight W φ t z ≤ K₀ * angleBr z.2 ^ (-n) :=
    fun z => hWdec z.1 z.2
  have hdpt : ∀ z, |g t z - f t z| ≤ Cb * (N : ℝ)⁻¹ * (K₀ * angleBr z.2 ^ (-n)) := fun z =>
    (hdiff z).trans (mul_le_mul_of_nonneg_left (hWb z) (by positivity))
  have hmeasg : Continuous (g t) := hC2.continuous
  have hslg : ∀ x, Integrable (fun v : Pos => g t (x, v)) := by
    intro x
    refine Integrable.mono' ((hslf x).add (hIvi.const_mul K₀) |>.const_mul Cb)
      (hmeasg.comp (Continuous.prodMk_right x)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (hpos _)]
    refine ((hcmp (x, v)).1).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hCb
    have := hWb (x, v)
    have h2 : (N : ℝ)⁻¹ * transportedWeight W φ t (x, v) ≤ K₀ * angleBr v ^ (-n) := by
      calc _ ≤ 1 * transportedWeight W φ t (x, v) :=
            mul_le_mul_of_nonneg_right hN1 (hWpos _).le
        _ ≤ _ := by simpa using this
    simp only [Pi.add_apply]
    linarith
  have hsc1 : ∀ z, ‖score g t z‖ ≤ Cσb 1 * (N : ℝ) ^ (1 : ℝ) := fun z => by
    have := (hsc 1 one_pos z)
    linarith [norm_nonneg (fderiv ℝ (score g t) z)]
  have hslf' : ∀ x, Integrable (fun v : Pos => f t (x, v)) := hslf
  have hsub : ∀ x, spatialDensity g t x - spatialDensity f t x = ∫ v : Pos, (g t (x, v) - f t (x, v)) :=
    fun x => (integral_sub (hslg x) (hslf' x)).symm
  have hfint : Integrable (f t) := hS.solution.integrable t
  have hρg : Integrable (spatialDensity g t) := hgint.integral_prod_left
  refine ⟨⟨hpos, hC2, hgint, hone, hslg, ?_⟩, ?_, hρg.sub hρfint, ?_, ?_, hρfint, ?_⟩
  · simpa using hsc1
  · intro x
    rw [hsub x]
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ v : Pos, |g t (x, v) - f t (x, v)|
        ≤ ∫ v : Pos, Cb * (N : ℝ)⁻¹ * (K₀ * angleBr v ^ (-n)) :=
          integral_mono ((hslg x).sub (hslf' x)).abs (hIvi.const_mul K₀ |>.const_mul _)
            fun v => hdpt (x, v)
      _ = Cb * K₀ * Iv * (N : ℝ)⁻¹ := by
          rw [integral_const_mul, integral_const_mul]; ring
      _ ≤ _ := by
          have : Cb * K₀ * Iv ≤ Cb * K₀ * Iv + Cb := by linarith
          exact mul_le_mul_of_nonneg_right this hNi0
  · have hdabs : Integrable (fun z => |g t z - f t z|) := (hgint.sub hfint).abs
    have hpt : ∀ x, |spatialDensity g t x - spatialDensity f t x| ≤
        ∫ v : Pos, |g t (x, v) - f t (x, v)| := fun x => by
      rw [hsub x]; exact abs_integral_le_integral_abs
    have hfub : ∫ z, |g t z - f t z| = ∫ x, ∫ v : Pos, |g t (x, v) - f t (x, v)| := by
      rw [Measure.volume_eq_prod, integral_prod _ (by simpa [Measure.volume_eq_prod] using hdabs)]
    calc ∫ x, |spatialDensity g t x - spatialDensity f t x|
        ≤ ∫ x, ∫ v : Pos, |g t (x, v) - f t (x, v)| :=
          integral_mono (hρg.sub hρfint).abs hdabs.integral_prod_left hpt
      _ = ∫ z, |g t z - f t z| := hfub.symm
      _ ≤ ∫ z, Cb * (N : ℝ)⁻¹ * transportedWeight W φ t z :=
          integral_mono hdabs (hWint.const_mul _) hdiff
      _ = Cb * (N : ℝ)⁻¹ := by
          rw [integral_const_mul]
          have : ∫ z, transportedWeight W φ t z = 1 := hW1
          rw [this, mul_one]
      _ ≤ _ := by
          have : Cb ≤ Cb * K₀ * Iv + Cb := by
            have := mul_nonneg (mul_nonneg hCb hK₀0) hIv0
            linarith
          exact mul_le_mul_of_nonneg_right this hNi0
  · intro x
    rw [abs_of_nonneg (hρf x).1]
    exact (hρf x).2
  · intro x y
    have hlip : LipschitzWith (Real.toNNReal C1) (spatialDensity f t) := by
      obtain ⟨hC1, hC1b⟩ := (hV f hS.solution hS.initial φ hS.characteristic).density_grad_le t htT'
      refine lipschitzWith_of_nnNorm_fderiv_le (hC1.differentiable one_ne_zero) fun x => ?_
      have := hC1b x
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
      exact this.trans (le_max_left _ _)
    have := hlip.dist_le_mul x y
    rw [Real.dist_eq, dist_eq_norm] at this
    simpa using this

/-- The integrand of `cutoffConv` is integrable for `h ∈ L¹ ∩ L^∞`. -/
theorem integrable_cutoffConv_integrand {ω ε C₀ : ℝ} {Kε : Pos → Pos} (hω : |ω| = 1)
    (hε : 0 < ε) (hC₀ : 0 ≤ C₀) (hK : IsCutoffKernel ω ε C₀ Kε) {h : Pos → ℝ} {R : ℝ}
    (hint : Integrable h) (hR : ∀ x, |h x| ≤ R) (x : Pos) :
    Integrable (fun y => h y • Kε (x - y)) := by
  have hpt : ∀ y, ‖h y • Kε (x - y)‖ ≤ (1 + C₀) * (R * (‖coulombKernel 1 (x - y)‖ *
      (Metric.ball x 1).indicator 1 y) + |h y|) := by
    intro y
    have h1 := aux_pointwise 1 hR one_pos x y
    rw [norm_smul, Real.norm_eq_abs] at h1 ⊢
    have h3 := cutoffKernel_norm_le_coulomb hω hε hC₀ hK (x - y)
    calc |h y| * ‖Kε (x - y)‖ ≤ |h y| * ((1 + C₀) * ‖coulombKernel 1 (x - y)‖) :=
          mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      _ = (1 + C₀) * (|h y| * ‖coulombKernel 1 (x - y)‖) := by ring
      _ ≤ _ := by
          gcongr
          simpa using h1
  have hnear := aux_near_int 1 one_pos x
  have hb : Integrable (fun y => (1 + C₀) * (R * (‖coulombKernel 1 (x - y)‖ *
      (Metric.ball x 1).indicator 1 y) + |h y|)) :=
    ((hnear.const_mul R).add hint.abs).const_mul _
  refine Integrable.mono' hb ?_ (Filter.Eventually.of_forall hpt)
  exact hint.aestronglyMeasurable.smul
    ((hK.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)

/-- **Bias bound** (rev3 R3.2.4, L588-594): `‖E_t - (1 - 1/N) E^{K_ε}‖ ≤ C (N⁻¹ + ε²)`. -/
theorem field_bias_bound {ω T β c κ : ℝ} {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ}
    {ϕ : Phase → ℝ} {Cg : ℝ} (hD : LongData ω T β c κ W n fin ϕ Cg) (C₀ : ℝ) :
    ∃ C : ℝ, ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase,
      LongSolution ω T β c fin f φ → ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos,
      IsCutoffKernel ω (cutoffScale β N) C₀ Kε → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : Pos,
      ‖selfField ω f t x - (1 - (N : ℝ)⁻¹) •
        ∫ y, spatialDensity (referenceDensity ϕ Cg W fin φ N) t y • Kε (x - y)‖ ≤
        C * ((N : ℝ)⁻¹ + cutoffScale β N ^ 2) := by
  have hω1 : |ω| = 1 := by
    have := hD.sign
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    rcases this with rfl | rfl <;> simp
  obtain ⟨Cs, Cd, Cρ, L, hset⟩ := refDensity_setup hD
  set C₁ : ℝ := max C₀ 0 with hC₁
  have hC₁0 : 0 ≤ C₁ := le_max_right _ _
  set A1 : ℝ := (2 * Real.pi * |ω| + 4 * Real.pi / 5 * C₁) * |L| with hA1
  set A2 : ℝ := (1 + C₁) * (4 * Real.pi * |Cd| + |Cd|) +
    (1 + C₁) * (4 * Real.pi * (|Cρ| + |Cd|) + 1) with hA2
  have hA10 : 0 ≤ A1 := by positivity
  have hA20 : 0 ≤ A2 := by positivity
  refine ⟨A1 + A2, ?_⟩
  intro f φ hS N hN Kε hK t ht x
  obtain ⟨hG, hdsup, hdint, hdL1, hρf, hρfint, hρfL⟩ := hset f φ hS N hN t ht
  set g := referenceDensity ϕ Cg W fin φ N with hg
  set ε := cutoffScale β N with hεdef
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNi0 : 0 ≤ (N : ℝ)⁻¹ := by positivity
  have hε : 0 < ε := by rw [hεdef]; unfold cutoffScale; positivity
  have hK' : IsCutoffKernel ω ε C₁ Kε :=
    ⟨hK.odd, hK.eq_outside, fun x y => (hK.lipschitz x y).trans (by gcongr; exact le_max_left _ _)⟩
  set ρf := spatialDensity f t with hρfdef
  set ρg := spatialDensity g t with hρgdef
  set h : Pos → ℝ := fun y => ρg y - ρf y with hh
  have hhR : ∀ y, |h y| ≤ |Cd| * (N : ℝ)⁻¹ := fun y =>
    (hdsup y).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hNi0)
  have hhL1 : ∫ y, |h y| ≤ |Cd| * (N : ℝ)⁻¹ :=
    hdL1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hNi0)
  have hgR : ∀ y, |ρg y| ≤ |Cρ| + |Cd| := fun y => by
    have h1 : ρg y = ρf y + h y := by simp [hh]
    rw [h1]
    refine (abs_add_le _ _).trans (add_le_add ((hρf y).trans (le_abs_self _)) ?_)
    exact (hhR y).trans (by
      calc |Cd| * (N : ℝ)⁻¹ ≤ |Cd| * 1 := by
            gcongr; exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N))
        _ = |Cd| := mul_one _)
  have hρgint : Integrable ρg := hG.integrable_rho
  have hρg1 : ∫ y, |ρg y| = 1 := by
    rw [show (fun y => |ρg y|) = ρg from funext fun y => abs_of_nonneg (hG.rho_nonneg y)]
    exact hG.integral_rho
  have hiF := integrable_cutoffConv_integrand hω1 hε hC₁0 hK' hρfint hρf x
  have hiG := integrable_cutoffConv_integrand hω1 hε hC₁0 hK' hρgint hgR x
  have hid : cutoffConv Kε h x = cutoffConv Kε ρg x - cutoffConv Kε ρf x := by
    unfold cutoffConv
    rw [← integral_sub hiG hiF]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp [hh, sub_smul]
  have e1 : selfField ω f t x - (1 - (N : ℝ)⁻¹) • cutoffConv Kε ρg x =
      (kernelConv ω ρf x - cutoffConv Kε ρf x) - cutoffConv Kε h x +
        (N : ℝ)⁻¹ • cutoffConv Kε ρg x := by
    rw [selfField_eq_kernelConv, hid]
    simp only [sub_smul, one_smul]
    abel
  have b1 := norm_kernelConv_sub_cutoffConv_le hε hC₁0 hK' hρfint hρf hρfL x
  have b2 := norm_cutoffConv_le hω1 hε hC₁0 hK' (hρgint.sub hρfint) hhR x
  have b3 := norm_cutoffConv_le hω1 hε hC₁0 hK' hρgint hgR x
  have hb2' : ‖cutoffConv Kε h x‖ ≤ (1 + C₁) * (4 * Real.pi * (|Cd| * (N : ℝ)⁻¹) +
      |Cd| * (N : ℝ)⁻¹) :=
    b2.trans (mul_le_mul_of_nonneg_left (add_le_add_right hhL1 _) (by positivity))
  have hb3' : (N : ℝ)⁻¹ * ‖cutoffConv Kε ρg x‖ ≤ (N : ℝ)⁻¹ *
      ((1 + C₁) * (4 * Real.pi * (|Cρ| + |Cd|) + 1)) :=
    mul_le_mul_of_nonneg_left (b3.trans (by rw [hρg1])) hNi0
  have hb1' : ‖kernelConv ω ρf x - cutoffConv Kε ρf x‖ ≤ A1 * ε ^ 2 := by
    refine b1.trans ?_
    have : 0 ≤ 2 * Real.pi * |ω| + 4 * Real.pi / 5 * C₁ := by positivity
    rw [hA1]
    have := mul_le_mul_of_nonneg_left (le_abs_self L) this
    nlinarith [sq_nonneg ε]
  show ‖selfField ω f t x - (1 - (N : ℝ)⁻¹) • cutoffConv Kε ρg x‖ ≤ _
  rw [e1]
  calc _ ≤ ‖kernelConv ω ρf x - cutoffConv Kε ρf x‖ + ‖cutoffConv Kε h x‖ +
        ‖(N : ℝ)⁻¹ • cutoffConv Kε ρg x‖ := by
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact norm_sub_le _ _
    _ ≤ A1 * ε ^ 2 + (1 + C₁) * (4 * Real.pi * (|Cd| * (N : ℝ)⁻¹) + |Cd| * (N : ℝ)⁻¹) +
        (N : ℝ)⁻¹ * ((1 + C₁) * (4 * Real.pi * (|Cρ| + |Cd|) + 1)) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hNi0]
        linarith
    _ = A1 * ε ^ 2 + A2 * (N : ℝ)⁻¹ := by rw [hA2]; ring
    _ ≤ _ := by nlinarith [mul_nonneg hA10 (sq_nonneg ε), mul_nonneg hA20 hNi0,
          mul_nonneg hA10 hNi0, mul_nonneg hA20 (sq_nonneg ε)]

/-- **Algebraic identity of `eq:canonical`** (rev3 L588-594): for an odd `Kε` and a pair kernel
`U(z, z') = (ψ z - ψ z')·Kε(x - x') - ψ z·Eq(x) - ψ z'·Eq(x')`, the sum `-∑ ψ_i·(F_i - E(x_i))`
equals `-N⁻¹ ∑_{i<j} U(z_i, z_j) + ∑ ψ_i·(E - (1 - 1/N) Eq)(x_i)`. -/
theorem canonical_identity {N : ℕ} (hN : 1 ≤ N) (ψ : Phase → Pos) (Kε : Pos → Pos)
    (hodd : ∀ x, Kε (-x) = -Kε x) (Eq E : Pos → Pos) (U : Phase → Phase → ℝ)
    (hU : ∀ z z', U z z' = inner ℝ (ψ z - ψ z') (Kε (z.1 - z'.1)) - inner ℝ (ψ z) (Eq z.1) -
      inner ℝ (ψ z') (Eq z'.1)) (Z : Config N) :
    -∑ i, inner ℝ (ψ (Z i)) (particleForce Kε Z i - E (Z i).1) =
      -(N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i, U (Z i) (Z j) +
        ∑ i, inner ℝ (ψ (Z i)) (E (Z i).1 - (1 - (N : ℝ)⁻¹) • Eq (Z i).1) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set g : Fin N → Fin N → ℝ := fun i j =>
    inner ℝ (ψ (Z i)) (Kε ((Z i).1 - (Z j).1)) - inner ℝ (ψ (Z i)) (Eq (Z i).1) with hg
  have hpair : ∀ i j, U (Z i) (Z j) = g i j + g j i := by
    intro i j
    rw [hU, hg]
    simp only
    have : Kε ((Z j).1 - (Z i).1) = -Kε ((Z i).1 - (Z j).1) := by
      rw [← hodd, neg_sub]
    rw [this, inner_neg_right, inner_sub_left]
    ring
  have h1 : ∑ i, ∑ j ∈ Finset.Ioi i, U (Z i) (Z j) = ∑ i, ∑ j ∈ Finset.univ.erase i, g i j := by
    rw [sum_erase_eq_sum_Ioi]
    simp_rw [hpair]
  have h2 : ∀ i : Fin N, ∑ j ∈ Finset.univ.erase i, g i j =
      (N : ℝ) * inner ℝ (ψ (Z i)) (particleForce Kε Z i) -
        ((N : ℝ) - 1) * inner ℝ (ψ (Z i)) (Eq (Z i).1) := by
    intro i
    rw [hg, Finset.sum_sub_distrib, ← inner_sum, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one]
    unfold particleForce
    rw [inner_smul_right]
    field_simp
  rw [h1]
  simp_rw [h2]
  simp only [inner_sub_right, inner_smul_right, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  field_simp
  ring

/-- `Q = Kε` is measurable and bounded. -/
theorem cutoffKernel_measurable_bdd {ω ε C₀ : ℝ} {Kε : Pos → Pos} (hω : |ω| = 1) (hε : 0 < ε)
    (hK : IsCutoffKernel ω ε C₀ Kε) : Measurable Kε ∧ ∃ B : ℝ, ∀ x, ‖Kε x‖ ≤ B := by
  refine ⟨hK.continuous.measurable, ?_⟩
  have hω' : ω ∈ ({1, -1} : Set ℝ) := by
    rcases abs_eq (zero_le_one) |>.1 hω with h | h <;> simp [h]
  exact ⟨_, cutoffKernel_norm_le hω' hε hK⟩

end CoulombCutoff
