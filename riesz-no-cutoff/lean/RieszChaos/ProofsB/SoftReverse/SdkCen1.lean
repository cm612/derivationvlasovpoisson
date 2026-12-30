module

public import RieszChaos.ProofsB.SoftReverse.SdkDiff3
public import RieszChaos.Proofs.Centring
public import RieszChaos.Proofs.Mass

/-! # Centring of the regularised kernel: basic facts (prefix `sdk_`) -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace ENNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.SoftUniform

lemma sdk_cont {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {t : ℝ} (ht : t ∈ softTimeInterval T) : Continuous (g t) :=
  (hD.regularity.slice_contDiff t ht).continuous

lemma sdk_vlasov_integral {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {t : ℝ} (ht : t ∈ softTimeInterval T)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (G : Phase → E) :
    ∫ z, G z ∂(vlasovMeasure g t) = ∫ z, g t z • G z ∂(volume : Measure Phase) := by
  unfold vlasovMeasure
  have hm : Measurable (fun z : Phase => ENNReal.ofReal (g t z)) :=
    ENNReal.measurable_ofReal.comp (sdk_cont hD ht).measurable
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top) G]
  congr 1
  funext z
  rw [ENNReal.toReal_ofReal (hD.pos t ht z).le]

lemma sdk_vlasov_integrable {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {t : ℝ} (ht : t ∈ softTimeInterval T)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (G : Phase → E) :
    Integrable G (vlasovMeasure g t) ↔ Integrable (fun z => g t z • G z) (volume : Measure Phase) := by
  unfold vlasovMeasure
  have hm : Measurable (fun z : Phase => ENNReal.ofReal (g t z)) :=
    ENNReal.measurable_ofReal.comp (sdk_cont hD ht).measurable
  rw [integrable_withDensity_iff_integrable_smul' hm
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
  refine integrable_congr (Filter.Eventually.of_forall fun z => ?_)
  simp [ENNReal.toReal_ofReal (hD.pos t ht z).le]

lemma sdk_mass_one {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {t : ℝ} (ht : t ∈ softTimeInterval T) :
    ∫ z : Phase, g t z = 1 := by
  have hI := hD.classical.integrable t ht
  have hnn : 0 ≤ᵐ[volume] g t := by
    filter_upwards with z
    exact (hD.pos t ht z).le
  have hp := hD.prob t ht
  have h1 : (vlasovMeasure g t) Set.univ = ENNReal.ofReal (∫ z : Phase, g t z) := by
    rw [vlasovMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ofReal_integral_eq_lintegral_ofReal hI hnn]
  rw [measure_univ] at h1
  exact ENNReal.ofReal_eq_one.mp h1.symm

/-- The score identity `g f · ⟪ψ, w⟫ = ∂_w g`. -/
lemma sdk_score_inner {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {t : ℝ} (ht : t ∈ softTimeInterval T)
    (z : Phase) (w : Pos) :
    g t z * ⟪velocityScore g t z, w⟫_ℝ = fderiv ℝ (g t) z (0, w) := by
  have hne : g t z ≠ 0 := (hD.pos t ht z).ne'
  have hd : Differentiable ℝ (g t) := (hD.regularity.slice_contDiff t ht).differentiable (by simp)
  have hφ : HasFDerivAt (fun u : Pos => (z.1, u)) (ContinuousLinearMap.inr ℝ Pos Pos) z.2 :=
    hasFDerivAt_prodMk_right z.1 z.2
  have hg : HasFDerivAt (fun u : Pos => g t (z.1, u))
      ((fderiv ℝ (g t) (z.1, z.2)).comp (ContinuousLinearMap.inr ℝ Pos Pos)) z.2 :=
    (hd (z.1, z.2)).hasFDerivAt.comp z.2 hφ
  have hlog := hg.log (by simpa using hne)
  have hval : velocityScore g t z =
      (InnerProductSpace.toDual ℝ Pos).symm
        (fderiv ℝ (fun u : Pos => Real.log (g t (z.1, u))) z.2) := by
    unfold velocityScore gradient
    rw [if_neg hne]
  rw [hval, InnerProductSpace.toDual_symm_apply, hlog.fderiv]
  change g t z * ((g t z)⁻¹ * fderiv ℝ (g t) z (0, w)) = fderiv ℝ (g t) z (0, w)
  field_simp

/-- Decay of the density and of its phase derivative, with the weight `japaneseBracket⁻⁸`. -/
lemma sdk_decay {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) :
    ∀ t ∈ softTimeInterval T, ∀ z : Phase,
      ‖g t z‖ ≤ C * japaneseBracket z ^ (-(8 : ℝ)) ∧
      ‖fderiv ℝ (g t) z‖ ≤ C * japaneseBracket z ^ (-(8 : ℝ)) := by
  intro t ht z
  have hb1 : 1 ≤ japaneseBracket z := pr_jb_one_le z
  have hb : 0 < japaneseBracket z := by linarith
  have hinv : japaneseBracket z ^ (-(8 : ℝ)) = (japaneseBracket z ^ 8)⁻¹ := by
    rw [show (-(8 : ℝ)) = -((8 : ℕ) : ℝ) by norm_num, Real.rpow_neg hb.le, Real.rpow_natCast]
  have h0 := hD.decay 0 (by norm_num) t ht z
  have h1 := hD.decay 1 (by norm_num) t ht z
  rw [norm_iteratedFDeriv_zero] at h0
  rw [norm_iteratedFDeriv_one] at h1
  have hp8 : 0 < japaneseBracket z ^ 8 := pow_pos hb 8
  have hle : japaneseBracket z ^ 8 ≤ japaneseBracket z ^ 14 :=
    pow_le_pow_right₀ hb1 (by norm_num)
  rw [hinv]
  constructor
  · rw [← div_eq_mul_inv, le_div_iff₀ hp8]
    have := mul_le_mul_of_nonneg_left hle (norm_nonneg (g t z))
    nlinarith
  · rw [← div_eq_mul_inv, le_div_iff₀ hp8]
    have := mul_le_mul_of_nonneg_left hle (norm_nonneg (fderiv ℝ (g t) z))
    nlinarith

end RieszChaos.ProofsB
