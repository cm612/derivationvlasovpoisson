module

public import RieszChaos.Soft.Setup
public import RieszChaos.ProofsB.SoftVlasovFrameCore
public import RieszChaos.ProofsB.SoftBetaContinuity
public import RieszChaos.Proofs.SchurOperator
public import RieszChaos.Proofs.Centring
public import RieszChaos.Proofs.RegBackward1
public import RieszChaos.Proofs.Propagator

/-!
# Exact-Coulomb operator data, soft-interval auxiliary lemmas (m1)

Soft-interval analogues of the Schur / representation / propagator lemmas of
`RieszChaos.Proofs.{SchurOperator,Centring,RegBackward1,Propagator}` for the
frozen exact-Coulomb setup of Section 8: the profile satisfies
`SoftProfileCoulomb T0 f` on `softTimeInterval T0 = Icc 0 T0` and the frame
satisfies `SoftVlasovFrameFields T0 f Φ`.

All declarations are prefixed `ecm1_`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-! ## Probability measures and density facts -/

theorem ecm1_isProbabilityMeasure_vlasovMeasure_zero {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0) :
    IsProbabilityMeasure (vlasovMeasure f 0) := by
  constructor
  rw [vlasovMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, hT0.le⟩
  have hint : Integrable (f 0) (volume : Measure Phase) := hf.classical.integrable 0 h0
  have hnn : 0 ≤ᵐ[volume] f 0 := by
    filter_upwards with z
    exact le_of_lt (hf.positive z)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, hf.initial_mass_one]
  simp

theorem ecm1_isProbabilityMeasure_vlasovMeasure {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : SoftVlasovFrameFields T0 f Φ)
    (hprob : IsProbabilityMeasure (vlasovMeasure f 0)) {t : ℝ}
    (ht : t ∈ softTimeInterval T0) : IsProbabilityMeasure (vlasovMeasure f t) := by
  rw [← (hΦ.pushes_measure t ht).map_eq]
  infer_instance

theorem ecm1_density_measurable {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    Measurable (fun z : Phase => ENNReal.ofReal (f t z)) :=
  ((hf.regularity.slice_contDiff t ht).continuous.measurable).ennreal_ofReal

theorem ecm1_vlasov_integral {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {t : ℝ} (ht : t ∈ softTimeInterval T0)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (g : Phase → E) :
    ∫ z, g z ∂(vlasovMeasure f t) = ∫ z, f t z • g z ∂(volume : Measure Phase) := by
  unfold vlasovMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (ecm1_density_measurable hf ht)
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top) g]
  congr 1
  funext z
  rw [ENNReal.toReal_ofReal (SoftProfileCoulomb.positive_at hf ht z).le]

theorem ecm1_vlasov_integrable {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {t : ℝ} (ht : t ∈ softTimeInterval T0)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : Phase → E) :
    Integrable g (vlasovMeasure f t) ↔
      Integrable (fun z => f t z • g z) (volume : Measure Phase) := by
  unfold vlasovMeasure
  rw [integrable_withDensity_iff_integrable_smul' (ecm1_density_measurable hf ht)
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
  have e : (fun z => (ENNReal.ofReal (f t z)).toReal • g z) = fun z => f t z • g z :=
    funext fun z => by rw [ENNReal.toReal_ofReal (SoftProfileCoulomb.positive_at hf ht z).le]
  rw [e]

theorem ecm1_spatialDensity_nonneg {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {t : ℝ} (ht : t ∈ softTimeInterval T0) (y : Pos) :
    0 ≤ spatialDensity f t y :=
  integral_nonneg fun v => (SoftProfileCoulomb.positive_at hf ht (y, v)).le

theorem ecm1_spatialDensity_integrable {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    Integrable (spatialDensity f t) (volume : Measure Pos) := by
  have hint : Integrable (f t) ((volume : Measure Pos).prod (volume : Measure Pos)) := by
    rw [← Measure.volume_eq_prod]; exact hf.classical.integrable t ht
  have hF := ((integrable_prod_iff hint.aestronglyMeasurable).1 hint).2
  refine hF.congr (Filter.Eventually.of_forall fun y => ?_)
  show ∫ v : Pos, ‖f t (y, v)‖ = spatialDensity f t y
  exact integral_congr_ae (Filter.Eventually.of_forall fun v =>
    Real.norm_of_nonneg (SoftProfileCoulomb.positive_at hf ht (y, v)).le)

theorem ecm1_vlasovMeasure_univ_eq_one {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0) {t : ℝ}
    (ht : t ∈ softTimeInterval T0) : (vlasovMeasure f t) Set.univ = 1 := by
  have hprob0 := ecm1_isProbabilityMeasure_vlasovMeasure_zero hf hT0
  have hprob := ecm1_isProbabilityMeasure_vlasovMeasure hΦ hprob0 ht
  exact hprob.measure_univ

theorem ecm1_spatialDensity_integral {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0) {t : ℝ}
    (ht : t ∈ softTimeInterval T0) :
    ∫ y : Pos, spatialDensity f t y = 1 := by
  have hI := hf.classical.integrable t ht
  have hint : Integrable (f t) ((volume : Measure Pos).prod (volume : Measure Pos)) := by
    rw [← Measure.volume_eq_prod]; exact hI
  have hmass : ∫ z : Phase, f t z = 1 := by
    have hnn : 0 ≤ᵐ[volume] f t := by
      filter_upwards with z
      exact (SoftProfileCoulomb.positive_at hf ht z).le
    have h1 : (vlasovMeasure f t) Set.univ = ENNReal.ofReal (∫ z : Phase, f t z) := by
      rw [vlasovMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        ofReal_integral_eq_lintegral_ofReal hI hnn]
    rw [ecm1_vlasovMeasure_univ_eq_one hf hΦ hT0 ht] at h1
    have h2 : ENNReal.ofReal (∫ z : Phase, f t z) = 1 := h1.symm
    exact (ENNReal.ofReal_eq_one.mp h2)
  unfold spatialDensity
  rw [← hmass, Measure.volume_eq_prod, integral_prod _ hint]

theorem ecm1_score_bound {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ softTimeInterval T0, ∀ z : Phase,
      ‖velocityScore f t z‖ ≤ B :=
  hf.score_boundedLipschitz.bounded

theorem ecm1_field_bound {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ softTimeInterval T0, ∀ x : Pos,
      ‖rieszField 2 f t x‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := hf.field_boundedLipschitz.bounded
  refine ⟨C, hC0, fun t ht x => ?_⟩
  simpa [rieszField, kernelRieszField, position] using hC t ht (x, 0)

theorem ecm1_field_measurable {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    Measurable (fun x : Pos => rieszField 2 f t x) := by
  have hc : ContinuousOn (fun p : ℝ × Pos => rieszField 2 f p.1 p.2)
      (softTimeInterval T0 ×ˢ (univ : Set Pos)) := by
    simpa [kernelRieszField, rieszField] using
      continuousOn_kernelRieszField_rieszKernel_two hf.regularity
  have hcomp : ContinuousOn ((fun p : ℝ × Pos => rieszField 2 f p.1 p.2) ∘
      (fun x : Pos => (t, x))) (univ : Set Pos) :=
    hc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x _ => ⟨ht, mem_univ _⟩)
  have hcont : Continuous (fun x : Pos => rieszField 2 f t x) :=
    continuousOn_univ.mp (by simpa [Function.comp_def] using hcomp)
  exact hcont.measurable

theorem ecm1_field_continuousOn {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) :
    ContinuousOn (fun p : ℝ × Pos => rieszField 2 f p.1 p.2)
      (softTimeInterval T0 ×ˢ (univ : Set Pos)) := by
  simpa [kernelRieszField, rieszField] using
    continuousOn_kernelRieszField_rieszKernel_two hf.regularity

theorem ecm1_decay_value {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ softTimeInterval T0, ∀ z : Phase,
      ‖f t z‖ ≤ C * japaneseBracket z ^ (-(8 : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := hf.regularity.rapid_decay 0 (by norm_num) 9
  refine ⟨C, hC0, fun t ht z => ?_⟩
  have hb1 : 1 ≤ japaneseBracket z := by
    unfold japaneseBracket phaseNormSq
    have h2 : (0 : ℝ) ≤ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by positivity
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) := Real.sqrt_le_sqrt (by linarith)
  have hb : 0 < japaneseBracket z := by linarith
  have hk := hC t ht z
  rw [norm_iteratedFDeriv_zero] at hk
  have hD : 0 ≤ ‖f t z‖ := norm_nonneg _
  have hinv : japaneseBracket z ^ (-(8 : ℝ)) = (japaneseBracket z ^ 8)⁻¹ := by
    rw [show (-(8 : ℝ)) = -((8 : ℕ) : ℝ) by norm_num, Real.rpow_neg hb.le,
      Real.rpow_natCast]
  rw [hinv, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hb 8)]
  have hmono : ‖f t z‖ * japaneseBracket z ^ 8 ≤
      ‖f t z‖ * japaneseBracket z ^ 9 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb1 (by norm_num)) hD
  nlinarith [hmono, hk]


/-! ## Score continuity, phase row bounds and the pulled-back operator -/

theorem ecm1_score_continuous {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0) {t : ℝ}
    (ht : t ∈ softTimeInterval T0) :
    Continuous (fun z : Phase => velocityScore f t z) := by
  have hc := soft_velocityScore_continuousOn hf hT0
  have hcomp : ContinuousOn ((fun p : ℝ × Phase => velocityScore f p.1 p.2) ∘
      (fun z : Phase => (t, z))) (univ : Set Phase) :=
    hc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun z _ => ⟨ht, mem_univ _⟩)
  exact continuousOn_univ.mp (by simpa [Function.comp_def] using hcomp)

theorem ecm1_phase_row_bound {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    ∃ CK : ENNReal, CK < ⊤ ∧ ∀ x : Pos,
      ∫⁻ w, ENNReal.ofReal ‖rieszKernel 2 (x - w.1)‖ ∂(vlasovMeasure f t) ≤ CK := by
  have hα : IsRieszExponent (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  obtain ⟨C, hC0, hC⟩ := ecm1_decay_value hf
  have hc0 : 0 ≤ C * 2 ^ 8 := mul_nonneg hC0 (by positivity)
  have hA0 : ∀ y : Pos, 0 ≤ (1 + ‖y‖) ^ (-(4 : ℝ)) := fun y =>
    Real.rpow_nonneg (by positivity) _
  have hpt : ∀ w : Phase, f t w ≤ C * 2 ^ 8 *
      ((1 + ‖w.1‖) ^ (-(4 : ℝ)) * (1 + ‖w.2‖) ^ (-(4 : ℝ))) := by
    intro w
    calc f t w ≤ ‖f t w‖ := Real.le_norm_self _
      _ ≤ C * (2 ^ 8 * ((1 + ‖w.1‖) ^ (-(4 : ℝ)) * (1 + ‖w.2‖) ^ (-(4 : ℝ)))) :=
          (hC t ht w).trans (mul_le_mul_of_nonneg_left (pr_jb_pow_bound w) hC0)
      _ = C * 2 ^ 8 * ((1 + ‖w.1‖) ^ (-(4 : ℝ)) * (1 + ‖w.2‖) ^ (-(4 : ℝ))) := by ring
  have hq := pr_weight_lintegral_lt_top (pr_q_integrable hα) (pr_q_nonneg 2)
  have hA := pr_weight_lintegral_lt_top pr_ipow4_integrable hA0
  refine ⟨ENNReal.ofReal (C * 2 ^ 8) * ((∫⁻ y, ENNReal.ofReal (pr_q 2 y) ∂(volume : Measure Pos)) +
      ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ))) ∂(volume : Measure Pos)) *
      ∫⁻ v, ENNReal.ofReal ((1 + ‖v‖) ^ (-(4 : ℝ))) ∂(volume : Measure Pos),
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.2 ⟨hq, hA⟩)) hA, fun x => ?_⟩
  have hs : Measurable (fun w : Phase => x - w.1) := measurable_const.sub measurable_fst
  have hmeasK : Measurable (fun w : Phase => ENNReal.ofReal ‖rieszKernel 2 (x - w.1)‖) :=
    ((pr_rieszKernel_measurable 2).comp hs).norm.ennreal_ofReal
  have hwd : ∫⁻ w, ENNReal.ofReal ‖rieszKernel 2 (x - w.1)‖ ∂(vlasovMeasure f t) =
      ∫⁻ w, ENNReal.ofReal (f t w) * ENNReal.ofReal ‖rieszKernel 2 (x - w.1)‖ ∂(volume : Measure Phase) :=
    lintegral_withDensity_eq_lintegral_mul _ (ecm1_density_measurable hf ht) hmeasK
  have hpw2 : ∀ w : Phase, ENNReal.ofReal ‖rieszKernel 2 (x - w.1)‖ * ENNReal.ofReal (f t w) ≤
      (ENNReal.ofReal ‖rieszKernel 2 (x - w.1)‖ * ENNReal.ofReal (C * 2 ^ 8 * (1 + ‖w.1‖) ^ (-(4 : ℝ)))) *
        ENNReal.ofReal ((1 + ‖w.2‖) ^ (-(4 : ℝ))) := by
    intro w
    have hK0 := norm_nonneg (rieszKernel 2 (x - w.1))
    have hA1 : 0 ≤ (1 + ‖w.1‖) ^ (-(4 : ℝ)) := hA0 w.1
    have hA2 : 0 ≤ (1 + ‖w.2‖) ^ (-(4 : ℝ)) := hA0 w.2
    have hkey : ‖rieszKernel 2 (x - w.1)‖ * f t w ≤
        (‖rieszKernel 2 (x - w.1)‖ * (C * 2 ^ 8 * (1 + ‖w.1‖) ^ (-(4 : ℝ)))) *
          (1 + ‖w.2‖) ^ (-(4 : ℝ)) := by
      calc ‖rieszKernel 2 (x - w.1)‖ * f t w ≤
            ‖rieszKernel 2 (x - w.1)‖ * (C * 2 ^ 8 *
              ((1 + ‖w.1‖) ^ (-(4 : ℝ)) * (1 + ‖w.2‖) ^ (-(4 : ℝ)))) :=
            mul_le_mul_of_nonneg_left (hpt w) hK0
        _ = _ := by ring
    have e1 : ENNReal.ofReal ‖rieszKernel 2 (x - w.1)‖ * ENNReal.ofReal (f t w) =
        ENNReal.ofReal (‖rieszKernel 2 (x - w.1)‖ * f t w) := (ENNReal.ofReal_mul hK0).symm
    have e2 : ENNReal.ofReal ‖rieszKernel 2 (x - w.1)‖ *
        ENNReal.ofReal (C * 2 ^ 8 * (1 + ‖w.1‖) ^ (-(4 : ℝ))) =
        ENNReal.ofReal (‖rieszKernel 2 (x - w.1)‖ * (C * 2 ^ 8 * (1 + ‖w.1‖) ^ (-(4 : ℝ)))) :=
      (ENNReal.ofReal_mul hK0).symm
    have e3 : ENNReal.ofReal (‖rieszKernel 2 (x - w.1)‖ * (C * 2 ^ 8 * (1 + ‖w.1‖) ^ (-(4 : ℝ)))) *
        ENNReal.ofReal ((1 + ‖w.2‖) ^ (-(4 : ℝ))) =
        ENNReal.ofReal ((‖rieszKernel 2 (x - w.1)‖ * (C * 2 ^ 8 * (1 + ‖w.1‖) ^ (-(4 : ℝ)))) *
          (1 + ‖w.2‖) ^ (-(4 : ℝ))) :=
      (ENNReal.ofReal_mul (mul_nonneg hK0 (mul_nonneg hc0 hA1))).symm
    rw [e1, e2, e3]
    exact ENNReal.ofReal_le_ofReal hkey
  have hKy : Measurable (fun y : Pos => ENNReal.ofReal ‖rieszKernel 2 (x - y)‖) :=
    ((pr_rieszKernel_measurable 2).comp (measurable_const.sub measurable_id)).norm.ennreal_ofReal
  have hAy : Measurable (fun y : Pos => ENNReal.ofReal (C * 2 ^ 8 * (1 + ‖y‖) ^ (-(4 : ℝ)))) :=
    ((measurable_const.mul ((measurable_const.add measurable_norm).pow_const _))).ennreal_ofReal
  have hGv : Measurable (fun v : Pos => ENNReal.ofReal ((1 + ‖v‖) ^ (-(4 : ℝ)))) :=
    ((measurable_const.add measurable_norm).pow_const _).ennreal_ofReal
  rw [hwd]
  calc ∫⁻ w, ENNReal.ofReal (f t w) * ENNReal.ofReal ‖rieszKernel 2 (x - w.1)‖ ∂(volume : Measure Phase)
      = ∫⁻ w, ENNReal.ofReal ‖rieszKernel 2 (x - w.1)‖ * ENNReal.ofReal (f t w) ∂(volume : Measure Phase) :=
        lintegral_congr fun w => mul_comm _ _
    _ ≤ ∫⁻ w, (ENNReal.ofReal ‖rieszKernel 2 (x - w.1)‖ *
          ENNReal.ofReal (C * 2 ^ 8 * (1 + ‖w.1‖) ^ (-(4 : ℝ)))) *
          ENNReal.ofReal ((1 + ‖w.2‖) ^ (-(4 : ℝ))) ∂(volume : Measure Phase) :=
        lintegral_mono hpw2
    _ = (∫⁻ y, ENNReal.ofReal ‖rieszKernel 2 (x - y)‖ *
          ENNReal.ofReal (C * 2 ^ 8 * (1 + ‖y‖) ^ (-(4 : ℝ))) ∂(volume : Measure Pos)) *
          ∫⁻ v, ENNReal.ofReal ((1 + ‖v‖) ^ (-(4 : ℝ))) ∂(volume : Measure Pos) :=
        lintegral_prod_mul (f := fun y : Pos => ENNReal.ofReal ‖rieszKernel 2 (x - y)‖ *
          ENNReal.ofReal (C * 2 ^ 8 * (1 + ‖y‖) ^ (-(4 : ℝ))))
          (g := fun v : Pos => ENNReal.ofReal ((1 + ‖v‖) ^ (-(4 : ℝ))))
          (((hKy.mul hAy)).aemeasurable) (hGv.aemeasurable)
    _ ≤ _ := mul_le_mul_of_nonneg_right (pr_row_yintegral hα hc0 x) zero_le

theorem ecm1_linK_measurable {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0) {t : ℝ}
    (ht : t ∈ softTimeInterval T0) :
    Measurable (fun p : Phase × Phase => linearisedKernel 2 f t p.1 p.2) := by
  have hψ : Measurable (fun z : Phase => velocityScore f t z) :=
    (ecm1_score_continuous hf hT0 ht).measurable
  have hp1 : Measurable (fun p : Phase × Phase => p.1.1) := measurable_fst.comp measurable_fst
  have hp2 : Measurable (fun p : Phase × Phase => p.2.1) := measurable_fst.comp measurable_snd
  have hF : Measurable (fun p : Phase × Phase => linearisedForceKernel 2 f t p.1 p.2) := by
    unfold linearisedForceKernel
    exact ((pr_rieszKernel_measurable 2).comp (hp1.sub hp2)).sub
      ((ecm1_field_measurable hf ht).comp hp1)
  unfold linearisedKernel
  exact Measurable.inner (hψ.comp measurable_fst) hF

theorem ecm1_pulled_bounds {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0) {t : ℝ}
    (ht : t ∈ softTimeInterval T0) :
    ∃ CR : ENNReal, CR < ⊤ ∧
      (∀ z : Phase, ∫⁻ z', ‖pulledBackKernel 2 f Φ t z z'‖ₑ ∂(vlasovMeasure f 0) ≤ CR) ∧
      (∀ z' : Phase, ∫⁻ z, ‖pulledBackKernel 2 f Φ t z z'‖ₑ ∂(vlasovMeasure f 0) ≤ CR) := by
  have hα : IsRieszExponent (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  obtain ⟨B, hB0, hB⟩ := ecm1_score_bound hf
  obtain ⟨M, hM0, hM⟩ := ecm1_field_bound hf
  obtain ⟨CK, hCK, hK⟩ := ecm1_phase_row_bound hf ht
  have hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero hf hT0
  have hprob : IsProbabilityMeasure (vlasovMeasure f t) :=
    ecm1_isProbabilityMeasure_vlasovMeasure hΦ hprob0 ht
  have hmp := hΦ.pushes_measure t ht
  have hfin : ENNReal.ofReal B * CK + ENNReal.ofReal (B * M) < ⊤ :=
    ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hCK, ENNReal.ofReal_lt_top⟩
  have hbound : ∀ x : Pos, ∫⁻ w, (ENNReal.ofReal B * ENNReal.ofReal ‖rieszKernel 2 (x - position w)‖ +
      ENNReal.ofReal (B * M)) ∂(vlasovMeasure f t) ≤ ENNReal.ofReal B * CK + ENNReal.ofReal (B * M) := by
    intro x
    have hs : Measurable (fun w : Phase => ENNReal.ofReal ‖rieszKernel 2 (x - position w)‖) :=
      ((pr_rieszKernel_measurable 2).comp
        (measurable_const.sub (measurable_fst))).norm.ennreal_ofReal
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const, measure_univ, mul_one]
    gcongr
    exact hK x
  refine ⟨ENNReal.ofReal B * CK + ENNReal.ofReal (B * M), hfin, fun z => ?_, fun z' => ?_⟩
  · have hJ : Measurable (fun w : Phase => (Φ t 0 z, w)) := measurable_const.prodMk measurable_id
    have hg : Measurable (fun w : Phase => ‖linearisedKernel 2 f t (Φ t 0 z) w‖ₑ) :=
      ((ecm1_linK_measurable hf hT0 ht).comp hJ).eNorm
    calc ∫⁻ z', ‖pulledBackKernel 2 f Φ t z z'‖ₑ ∂(vlasovMeasure f 0)
        = ∫⁻ w, ‖linearisedKernel 2 f t (Φ t 0 z) w‖ₑ ∂(vlasovMeasure f t) := hmp.lintegral_comp hg
      _ ≤ ∫⁻ w, (ENNReal.ofReal B * ENNReal.ofReal ‖rieszKernel 2 (position (Φ t 0 z) - position w)‖ +
            ENNReal.ofReal (B * M)) ∂(vlasovMeasure f t) :=
          lintegral_mono fun w => pr_enorm_linK_le (hB t ht) (fun x => hM t ht x) hB0 _ _
      _ ≤ _ := hbound (position (Φ t 0 z))
  · have hJ : Measurable (fun w : Phase => (w, Φ t 0 z')) := measurable_id.prodMk measurable_const
    have hg : Measurable (fun w : Phase => ‖linearisedKernel 2 f t w (Φ t 0 z')‖ₑ) :=
      ((ecm1_linK_measurable hf hT0 ht).comp hJ).eNorm
    calc ∫⁻ z, ‖pulledBackKernel 2 f Φ t z z'‖ₑ ∂(vlasovMeasure f 0)
        = ∫⁻ w, ‖linearisedKernel 2 f t w (Φ t 0 z')‖ₑ ∂(vlasovMeasure f t) := hmp.lintegral_comp hg
      _ ≤ ∫⁻ w, (ENNReal.ofReal B * ENNReal.ofReal ‖rieszKernel 2 (position (Φ t 0 z') - position w)‖ +
            ENNReal.ofReal (B * M)) ∂(vlasovMeasure f t) :=
          lintegral_mono fun w => by
            have h1 := pr_enorm_linK_le (hB t ht) (fun x => hM t ht x) hB0 w (Φ t 0 z')
            rw [pr_norm_riesz_sub_comm] at h1
            exact h1
      _ ≤ _ := hbound (position (Φ t 0 z'))

theorem ecm1_exists_pulledBackOperator {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0) :
    ∃ Tfam : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)),
      ∀ t ∈ softTimeInterval T0,
        RepresentsIntegralOperator (pulledBackKernel 2 f Φ t) (Tfam t) := by
  have hex : ∀ t : ℝ, ∃ T' : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0),
      t ∈ softTimeInterval T0 →
        RepresentsIntegralOperator (pulledBackKernel 2 f Φ t) T' := by
    intro t
    by_cases ht : t ∈ softTimeInterval T0
    · obtain ⟨CR, hCR, hrow, hcol⟩ := ecm1_pulled_bounds hf hΦ hT0 ht
      have hΦm : Measurable (Φ t 0) := (hΦ.pushes_measure t ht).measurable
      have hLm : Measurable (Function.uncurry (linearisedKernel 2 f t)) :=
        ecm1_linK_measurable hf hT0 ht
      have hKm : Measurable (Function.uncurry (pulledBackKernel 2 f Φ t)) :=
        pr_uncurry_comp_measurable hLm hΦm
      obtain ⟨T', hT'⟩ := pr_schur_exists_operator (μ := vlasovMeasure f 0) hKm
        (Cr := CR.toNNReal) (Cc := CR.toNNReal)
        (Filter.Eventually.of_forall fun z => by
          rw [ENNReal.coe_toNNReal hCR.ne]; exact hrow z)
        (Filter.Eventually.of_forall fun z' => by
          rw [ENNReal.coe_toNNReal hCR.ne]; exact hcol z')
      exact ⟨T', fun _ => hT'⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose Tfam hTfam using hex
  exact ⟨Tfam, fun t ht => hTfam t ht⟩

/-! ## Regularised pulled-back kernel: bounds, measurability, continuity -/

theorem ecm1_kernel_field_bound {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0) {t : ℝ}
    (ht : t ∈ softTimeInterval T0) {G : Pos → Pos} {M : ℝ}
    (hGb : ∀ y, ‖G y‖ ≤ M) (x : Pos) :
    ‖∫ y : Pos, spatialDensity f t y • G (x - y)‖ ≤ M := by
  have hρI : Integrable (spatialDensity f t) (volume : Measure Pos) :=
    ecm1_spatialDensity_integrable hf ht
  calc ‖∫ y : Pos, spatialDensity f t y • G (x - y)‖
      ≤ ∫ y : Pos, M * spatialDensity f t y :=
        norm_integral_le_of_norm_le (hρI.const_mul M)
          (Filter.Eventually.of_forall fun y => by
            rw [norm_smul, Real.norm_of_nonneg (ecm1_spatialDensity_nonneg hf ht y)]
            exact (mul_le_mul_of_nonneg_left (hGb _)
              (ecm1_spatialDensity_nonneg hf ht y)).trans_eq (mul_comm _ _))
    _ = M := by
      rw [integral_const_mul, ecm1_spatialDensity_integral hf hΦ hT0 ht, mul_one]

theorem ecm1_reg_linearised_bound {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    {t : ℝ} (ht : t ∈ softTimeInterval T0) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ z : Phase, ‖velocityScore f t z‖ ≤ B) (w w' : Phase) :
    ‖regularisedLinearisedKernel 2 χ R f t w w'‖ ≤ B * (R ^ (-2 : ℝ) + R ^ (-2 : ℝ)) := by
  have hα : IsRieszExponent (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  unfold regularisedLinearisedKernel regularisedForceKernel
  refine (norm_inner_le_norm _ _).trans ?_
  have hK := pr_regKernel_bound hα hχ hR (position w - position w')
  have hE := ecm1_kernel_field_bound hf hΦ hT0 ht
    (fun y => pr_regKernel_bound hα hχ hR y) (position w)
  exact mul_le_mul (hB w) ((norm_sub_le _ _).trans (add_le_add hK hE)) (norm_nonneg _) hB0

theorem ecm1_regPulled_bound {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
      |regularisedPulledBackKernel 2 χ R f Φ t z z'| ≤ M := by
  obtain ⟨B, hB0, hB⟩ := ecm1_score_bound hf
  refine ⟨B * (R ^ (-2 : ℝ) + R ^ (-2 : ℝ)), mul_nonneg hB0 (by positivity),
    fun t ht z z' => ?_⟩
  unfold regularisedPulledBackKernel
  exact ecm1_reg_linearised_bound hf hΦ hT0 hχ hR ht hB0 (hB t ht) _ _

theorem ecm1_kernel_field_measurable {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {t : ℝ} (ht : t ∈ softTimeInterval T0)
    {G : Pos → Pos} (hGm : Measurable G) :
    Measurable (fun x : Pos => ∫ y : Pos, spatialDensity f t y • G (x - y)) := by
  have hρ : StronglyMeasurable (fun y : Pos => spatialDensity f t y) :=
    (soft_spatialDensity_continuous hf ht).stronglyMeasurable
  have hF : StronglyMeasurable (fun p : Pos × Pos => spatialDensity f t p.2 • G (p.1 - p.2)) :=
    (hρ.comp_measurable measurable_snd).smul
      (hGm.comp (measurable_fst.sub measurable_snd)).stronglyMeasurable
  exact (hF.integral_prod_right').measurable

theorem ecm1_reg_pulled_measurable {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) {t : ℝ}
    (ht : t ∈ softTimeInterval T0) :
    Measurable (Function.uncurry (regularisedPulledBackKernel 2 χ R f Φ t)) := by
  have hKm := pr_regKernel_measurable (α := 2) hχ hR
  have hΦm : Measurable (Φ t 0) := (hΦ.pushes_measure t ht).measurable
  have hψ := (ecm1_score_continuous hf hT0 ht).measurable
  have hp1 : Measurable (fun p : Phase × Phase => p.1.1) := measurable_fst.comp measurable_fst
  have hp2 : Measurable (fun p : Phase × Phase => p.2.1) := measurable_fst.comp measurable_snd
  have h1 : Measurable (fun p : Phase × Phase => regularisedKernel 2 χ R (p.1.1 - p.2.1)) :=
    hKm.comp (hp1.sub hp2)
  have h2 : Measurable (fun p : Phase × Phase => regularisedRieszField 2 χ R f t p.1.1) :=
    (ecm1_kernel_field_measurable hf ht (pr_regKernel_measurable (α := 2) hχ hR)).comp hp1
  have hF : Measurable (fun p : Phase × Phase => regularisedForceKernel 2 χ R f t p.1 p.2) :=
    h1.sub h2
  have hcomp : Measurable (fun p : Phase × Phase =>
      regularisedLinearisedKernel 2 χ R f t (Φ t 0 p.1) (Φ t 0 p.2)) := by
    have hG := hF.comp ((hΦm.comp measurable_fst).prodMk (hΦm.comp measurable_snd))
    exact Measurable.inner (hψ.comp (hΦm.comp measurable_fst)) hG
  exact hcomp

theorem ecm1_regField_continuousOn {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) :
    ContinuousOn (fun p : ℝ × Pos => regularisedRieszField 2 χ R f p.1 p.2)
      (softTimeInterval T0 ×ˢ (univ : Set Pos)) := by
  obtain ⟨W, C, hC0, hWint, hWb, -⟩ := soft_exists_spatialMajorant hf hT0
  have hα : IsRieszExponent (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  have hKc := pr_regKernel_continuous hα hχ hR
  have hKb : ∀ y : Pos, ‖regularisedKernel 2 χ R y‖ ≤ R ^ (-2 : ℝ) :=
    fun y => pr_regKernel_bound hα hχ hR y
  have hρc := soft_spatialDensity_continuousOn hf.regularity
  unfold regularisedRieszField
  refine continuousOn_of_dominated (bound := fun y => W y * R ^ (-2 : ℝ)) ?_ ?_ ?_ ?_
  · intro p hp
    exact ((soft_spatialDensity_continuous hf hp.1).smul
      (hKc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · intro p hp
    refine Filter.Eventually.of_forall fun y => ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hWb p.1 hp.1 y) (hKb _) (norm_nonneg _)
      ((abs_nonneg _).trans (hWb p.1 hp.1 y))
  · exact hWint.mul_const _
  · refine Filter.Eventually.of_forall fun y => ?_
    have hρ : ContinuousOn (fun p : ℝ × Pos => spatialDensity f p.1 y)
        (softTimeInterval T0 ×ˢ (univ : Set Pos)) :=
      hρc.comp (continuous_fst.prodMk continuous_const).continuousOn
        (fun p hp => ⟨hp.1, mem_univ _⟩)
    have hK : ContinuousOn (fun p : ℝ × Pos => regularisedKernel 2 χ R (p.2 - y))
        (softTimeInterval T0 ×ˢ (univ : Set Pos)) :=
      (hKc.comp (continuous_snd.sub continuous_const)).continuousOn
    exact hρ.smul hK

theorem ecm1_flow_time_continuousOn {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : SoftVlasovFrameFields T0 f Φ) (z : Phase) :
    ContinuousOn (fun t : ℝ => Φ t 0 z) (softTimeInterval T0) := by
  have hc : ContinuousOn (fun p : ℝ × Phase => Φ p.1 0 p.2)
      (softTimeInterval T0 ×ˢ (univ : Set Phase)) := hΦ.contDiffOn.continuousOn
  have hmap : ContinuousOn (fun t : ℝ => (t, z)) (softTimeInterval T0) :=
    continuousOn_id.prodMk continuousOn_const
  exact hc.comp hmap (fun t ht => ⟨ht, mem_univ _⟩)

theorem ecm1_regPulled_continuousOn_time {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) (z z' : Phase) :
    ContinuousOn (fun t => regularisedPulledBackKernel 2 χ R f Φ t z z')
      (softTimeInterval T0) := by
  have hΦz := ecm1_flow_time_continuousOn hΦ z
  have hΦz' := ecm1_flow_time_continuousOn hΦ z'
  have hpz : ContinuousOn (fun t => (Φ t 0 z).1) (softTimeInterval T0) :=
    continuous_fst.comp_continuousOn hΦz
  have hpz' : ContinuousOn (fun t => (Φ t 0 z').1) (softTimeInterval T0) :=
    continuous_fst.comp_continuousOn hΦz'
  have hS : ContinuousOn (fun t => velocityScore f t (Φ t 0 z)) (softTimeInterval T0) :=
    (soft_velocityScore_continuousOn hf hT0).comp
      (continuousOn_id.prodMk hΦz) (fun t ht => ⟨ht, mem_univ _⟩)
  have hα : IsRieszExponent (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  have hK : ContinuousOn (fun t => regularisedKernel 2 χ R ((Φ t 0 z).1 - (Φ t 0 z').1))
      (softTimeInterval T0) :=
    (pr_regKernel_continuous hα hχ hR).comp_continuousOn (hpz.sub hpz')
  have hE : ContinuousOn (fun t => regularisedRieszField 2 χ R f t (Φ t 0 z).1)
      (softTimeInterval T0) :=
    (ecm1_regField_continuousOn hf hT0 hχ hR).comp (continuousOn_id.prodMk hpz)
      (fun t ht => ⟨ht, mem_univ _⟩)
  unfold regularisedPulledBackKernel regularisedLinearisedKernel regularisedForceKernel
    position
  exact hS.inner (hK.sub hE)

theorem ecm1_regTR_exists {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) :
    ∃ TR : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)),
      ∀ t ∈ softTimeInterval T0,
        RepresentsIntegralOperator (regularisedPulledBackKernel 2 χ R f Φ t) (TR t) := by
  haveI := ecm1_isProbabilityMeasure_vlasovMeasure_zero hf hT0
  obtain ⟨M, hM0, hM⟩ := ecm1_regPulled_bound hf hΦ hT0 hχ hR
  have hex : ∀ t : ℝ, ∃ S : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0),
      t ∈ softTimeInterval T0 →
        RepresentsIntegralOperator (regularisedPulledBackKernel 2 χ R f Φ t) S := by
    intro t
    by_cases ht : t ∈ softTimeInterval T0
    · have hKm : Measurable
          (Function.uncurry (regularisedPulledBackKernel 2 χ R f Φ t)) :=
        ecm1_reg_pulled_measurable hf hΦ hT0 hχ hR ht
      have hMn : ∀ z z', ‖regularisedPulledBackKernel 2 χ R f Φ t z z'‖ ≤ M :=
        fun z z' => by rw [Real.norm_eq_abs]; exact hM t ht z z'
      obtain ⟨S, hS⟩ := pr_schur_exists_operator (μ := vlasovMeasure f 0) hKm
        (Cr := Real.toNNReal M) (Cc := Real.toNNReal M)
        (Filter.Eventually.of_forall fun z => pr_bounded_row (μ := vlasovMeasure f 0) hMn z)
        (Filter.Eventually.of_forall fun z' => pr_bounded_col (μ := vlasovMeasure f 0) hMn z')
      exact ⟨S, fun _ => hS⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose TR hTR using hex
  exact ⟨TR, hTR⟩

theorem ecm1_regTR_continuousOn {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    {TR : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))}
    (hrep : ∀ t ∈ softTimeInterval T0,
      RepresentsIntegralOperator (regularisedPulledBackKernel 2 χ R f Φ t) (TR t)) :
    ContinuousOn TR (softTimeInterval T0) := by
  haveI := ecm1_isProbabilityMeasure_vlasovMeasure_zero hf hT0
  obtain ⟨M, hM0, hM⟩ := ecm1_regPulled_bound hf hΦ hT0 hχ hR
  exact rb_norm_continuousOn_of_kernel hM0 hrep
    (fun t ht => ecm1_reg_pulled_measurable hf hΦ hT0 hχ hR ht)
    (fun t ht x y => hM t ht x y)
    (fun x y => ecm1_regPulled_continuousOn_time hf hΦ hT0 hχ hR x y)

theorem ecm1_exists_linearisedPropagator {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    {Tfam : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))}
    (hrep : ∀ t ∈ softTimeInterval T0,
      RepresentsIntegralOperator (regularisedPulledBackKernel 2 χ R f Φ t) (Tfam t))
    (hcont : ContinuousOn Tfam (softTimeInterval T0)) :
    ∃ U : ℝ → ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)),
      IsLinearisedPropagator (softTimeInterval T0)
        (regularisedPulledBackKernel 2 χ R f Φ) Tfam U :=
  exists_isLinearisedPropagator_proof (a := 0) (b := T0) hrep hcont

/-! ## Degenerate scale `R = 0` (N = 0) -/

lemma ecm1_regPulled_eq_zero_of_nonpos {α : ℝ} {χ : ℝ → ℝ} {R : ℝ} (hR : ¬ 0 < R)
    (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) (t : ℝ) :
    regularisedPulledBackKernel α χ R f Φ t = fun _ _ => 0 := by
  funext z z'
  simp [regularisedPulledBackKernel, regularisedLinearisedKernel, regularisedForceKernel,
    regularisedRieszField, regularisedKernel_of_nonpos hR]

theorem ecm1_exists_zeroScalePropagator {σ T0 : ℝ} (hσ : 0 < σ) {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} (hT0 : 0 < T0) :
    ∃ (Td0 : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)))
      (Ud0 : ℝ → ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))),
      (∀ t ∈ softTimeInterval T0,
        RepresentsIntegralOperator
          (regularisedPulledBackKernel 2 χ (softCutoffScale σ 0) f Φ t) (Td0 t)) ∧
      IsLinearisedPropagator (softTimeInterval T0)
        (regularisedPulledBackKernel 2 χ (softCutoffScale σ 0) f Φ) Td0 Ud0 := by
  have hscale : softCutoffScale σ 0 = 0 := softCutoffScale_zero hσ
  have hker : ∀ t : ℝ, regularisedPulledBackKernel 2 χ (softCutoffScale σ 0) f Φ t =
      fun _ _ => 0 := by
    intro t
    rw [hscale]
    exact ecm1_regPulled_eq_zero_of_nonpos (by norm_num) f Φ t
  have hrep : ∀ t ∈ softTimeInterval T0,
      RepresentsIntegralOperator
        (regularisedPulledBackKernel 2 χ (softCutoffScale σ 0) f Φ t) (0 : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)) := by
    intro t ht
    rw [hker t]
    intro g
    filter_upwards [Lp.coeFn_zero ℝ 2 (vlasovMeasure f 0)] with x hx
    change (0 : Lp ℝ 2 (vlasovMeasure f 0)) x = ∫ y : Phase, (0 : ℝ) * (g : Phase → ℝ) y ∂(vlasovMeasure f 0)
    rw [hx]
    simp
  refine ⟨fun _ => 0, fun _ _ => 1, hrep, ?_⟩
  refine ⟨fun s hs => rfl, fun t ht s hs r hr => by ext x; simp, ?_, ?_, ?_⟩
  · intro s hs t ht g
    simp
  · intro s hs t ht g
    simp
  · intro t ht
    exact hrep t ht

end RieszChaos.ProofsB
