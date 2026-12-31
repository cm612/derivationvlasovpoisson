module

public import RieszChaos.ProofsB.S3.MixGoodLawDecay
public import RieszChaos.ProofsB.S3.MixGoodLawMeasure

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal

namespace RieszChaos.ProofsB.MixAdapters

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

/-! ## Elementary regularity and mass of the mixture law -/

/-- Each time slice of `F N` is continuous. -/
lemma mixture_F_continuous {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ} {G : Phase → ℝ}
    (hflat : FlatProfile α T g)
    (hchar : IsVlasovCharacteristicFamily α T g Φ) (hGcont : Continuous G)
    (hF : ∀ (N : ℕ) (t : ℝ) (z : Phase), t ∈ profileTimeInterval T →
      F N t z = (1 - mixWeight N) * g t z + mixWeight N * mixComp G Φ t z)
    (N : ℕ) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Continuous (F N t) := by
  have hgt : Continuous (g t) := (hflat.schwartz.contDiff t ht).continuous
  have hht : Continuous (fun z : Phase => mixComp G Φ t z) :=
    mixComp_continuous hchar hGcont ht
  have hfun : F N t = fun z : Phase => (1 - mixWeight N) * g t z +
      mixWeight N * mixComp G Φ t z := by
    funext z
    exact hF N t z ht
  rw [hfun]
  exact (continuous_const.mul hgt).add (continuous_const.mul hht)

/-- The probability measure `vlasovMeasure g t` of a flat Vlasov frame. -/
lemma flat_vlasovMeasure_prob {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hflat : FlatProfile α T g)
    (hframe : IsVlasovFrame α T g Φ) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    IsProbabilityMeasure (vlasovMeasure g t) := by
  haveI hprob0 : IsProbabilityMeasure (vlasovMeasure g 0) :=
    RieszChaos.FlatProfile.isProbabilityMeasure_vlasovMeasure_zero hflat
  have hmp := hframe.pushes_measure t ht
  rw [← hmp.map_eq]
  infer_instance

/-- The mixture law is a probability measure (for `N ≥ 1`, where `η_N > 0`). -/
lemma mixture_F_probability {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ} {G : Phase → ℝ}
    (hα : IsRieszExponent α) (hflat : FlatProfile α T g)
    (hframe : IsVlasovFrame α T g Φ)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T g)) Φ)
    (hGcont : Continuous G) (hGint : Integrable G)
    (hGpos : ∀ z : Phase, 0 ≤ G z)
    (hGmass : (∫ z : Phase, G z) = 1)
    (hnonneg : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 ≤ g t z)
    (hF : ∀ (N : ℕ) (t : ℝ) (z : Phase), t ∈ profileTimeInterval T →
      F N t z = (1 - mixWeight N) * g t z + mixWeight N * mixComp G Φ t z)
    (N : ℕ) (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    IsProbabilityMeasure (vlasovMeasure (F N) t) := by
  haveI hg : IsProbabilityMeasure (vlasovMeasure g t) :=
    flat_vlasovMeasure_prob hflat hframe ht
  haveI hh : IsProbabilityMeasure (vlasovMeasure (mixComp G Φ) t) :=
    component_vlasovMeasure_prob hα hflat hclamped hGcont hGint hGpos hGmass t
  rw [vlasovMeasure_mixture_eq hflat hframe.characteristics hGcont hnonneg hGpos hF N ht]
  constructor
  rw [Measure.add_apply, smul_apply, smul_apply, measure_univ, measure_univ]
  simp only [smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (one_sub_mixWeight_nonneg N) (mixWeight_nonneg N)]
  have hsum : 1 - mixWeight N + mixWeight N = 1 := by ring
  rw [hsum, ENNReal.ofReal_one]

/-- The total mass of the mixture density is one. -/
lemma mixture_F_mass_one {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ} {G : Phase → ℝ}
    (hα : IsRieszExponent α) (hflat : FlatProfile α T g)
    (hframe : IsVlasovFrame α T g Φ)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T g)) Φ)
    (hGcont : Continuous G) (hGint : Integrable G)
    (hGpos : ∀ z : Phase, 0 ≤ G z)
    (hGmass : (∫ z : Phase, G z) = 1)
    (hnonneg : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 ≤ g t z)
    (hF : ∀ (N : ℕ) (t : ℝ) (z : Phase), t ∈ profileTimeInterval T →
      F N t z = (1 - mixWeight N) * g t z + mixWeight N * mixComp G Φ t z)
    (N : ℕ) (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    (∫ z : Phase, F N t z) = 1 := by
  haveI hprob : IsProbabilityMeasure (vlasovMeasure (F N) t) :=
    mixture_F_probability hα hflat hframe hclamped hGcont hGint hGpos hGmass
      hnonneg hF N hN ht
  have hmeas : Measurable (fun z : Phase => ENNReal.ofReal (F N t z)) :=
    ENNReal.measurable_ofReal.comp
      (mixture_F_measurable hflat hframe.characteristics hGcont hF N ht)
  have h1 : (∫ z : Phase, F N t z) =
      ∫ z : Phase, (1 : ℝ) ∂(vlasovMeasure (F N) t) := by
    unfold vlasovMeasure
    rw [integral_withDensity_eq_integral_toReal_smul hmeas
      (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top) (fun _ : Phase => (1 : ℝ))]
    apply integral_congr_ae
    filter_upwards with z
    rw [ENNReal.toReal_ofReal (mixture_F_nonneg hnonneg hGpos hF N ht z)]
    simp
  rw [h1, integral_const]
  simp [Measure.real, measure_univ]

/-! ## Explicit decay forms used by the S2 law adapters -/

/-- `F N t` is integrable against Lebesgue measure. -/
lemma mixture_F_integrable {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ} {G : Phase → ℝ}
    (hflat : FlatProfile α T g)
    (hchar : IsVlasovCharacteristicFamily α T g Φ) (hGcont : Continuous G)
    (hGdec : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Phase,
      (1 + ‖w‖) ^ k * |G w| ≤ C)
    (hfgrow : ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ t ∈ profileTimeInterval T, ∀ w : Phase,
      ‖Φ t 0 w‖ ≤ Cf * (1 + ‖w‖))
    (hnonneg : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 ≤ g t z)
    (hGpos : ∀ z : Phase, 0 ≤ G z)
    (hF : ∀ (N : ℕ) (t : ℝ) (z : Phase), t ∈ profileTimeInterval T →
      F N t z = (1 - mixWeight N) * g t z + mixWeight N * mixComp G Φ t z)
    (N : ℕ) (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Integrable (F N t) (volume : Measure Phase) := by
  obtain ⟨C, hC0, hC⟩ := mixture_F_decay hflat hchar hGdec hfgrow hnonneg hGpos hF 8
  have hmeas : Measurable (F N t) :=
    mixture_F_measurable hflat hchar hGcont hF N ht
  have hbound : ∀ z : Phase, ‖F N t z‖ ≤ C * (1 + ‖z‖) ^ (-(8 : ℝ)) := by
    intro z
    have h := hC N hN t ht z
    have hnn := mixture_F_nonneg hnonneg hGpos hF N ht z
    have hnn' : |F N t z| = F N t z := abs_of_nonneg hnn
    rw [hnn'] at h
    rw [Real.norm_eq_abs, hnn']
    have hpos : 0 < 1 + ‖z‖ := by positivity
    have hle : F N t z ≤ C / (1 + ‖z‖) ^ 8 := by
      rw [le_div_iff₀ (pow_pos hpos 8)]
      have heq : F N t z * (1 + ‖z‖) ^ 8 = (1 + ‖z‖) ^ 8 * F N t z := by ring
      rw [heq]
      exact h
    rw [show (-(8 : ℝ)) = -((8 : ℕ) : ℝ) by norm_num,
      RieszChaos.Proofs.pr_rpow_neg_nat hpos 8]
    rw [div_eq_mul_inv] at hle
    exact hle
  exact (one_add_norm_phase_integrable_neg_eight.const_mul C).mono'
    hmeas.aestronglyMeasurable (Filter.Eventually.of_forall hbound)

/-- Gaussian spatial and velocity decay of `F N`, uniform in `N ≥ 1`. -/
lemma mixture_F_gaussian_decay {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ} {G : Phase → ℝ}
    (hflat : FlatProfile α T g)
    (hchar : IsVlasovCharacteristicFamily α T g Φ)
    (hGdec : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Phase,
      (1 + ‖w‖) ^ k * |G w| ≤ C)
    (hfgrow : ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ t ∈ profileTimeInterval T, ∀ w : Phase,
      ‖Φ t 0 w‖ ≤ Cf * (1 + ‖w‖))
    (hnonneg : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 ≤ g t z)
    (hGpos : ∀ z : Phase, 0 ≤ G z)
    (hF : ∀ (N : ℕ) (t : ℝ) (z : Phase), t ∈ profileTimeInterval T →
      F N t z = (1 - mixWeight N) * g t z + mixWeight N * mixComp G Φ t z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ t ∈ profileTimeInterval T, ∀ x v : Pos,
        F N t (x, v) ≤ C * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := mixture_F_decay hflat hchar hGdec hfgrow hnonneg hGpos hF 8
  refine ⟨C, hC0, ?_⟩
  intro N hN t ht x v
  have h := hC N hN t ht (x, v)
  have hnn := mixture_F_nonneg hnonneg hGpos hF N ht (x, v)
  rw [abs_of_nonneg hnn] at h
  have hx : (1 + ‖x‖ ^ 2) ^ 2 ≤ (1 + ‖x‖) ^ 4 := by
    have h1 : 1 + ‖x‖ ^ 2 ≤ (1 + ‖x‖) ^ 2 := by nlinarith [norm_nonneg x]
    calc (1 + ‖x‖ ^ 2) ^ 2 ≤ ((1 + ‖x‖) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
      _ = (1 + ‖x‖) ^ 4 := by ring
  have hv : (1 + ‖v‖ ^ 2) ^ 2 ≤ (1 + ‖v‖) ^ 4 := by
    have h1 : 1 + ‖v‖ ^ 2 ≤ (1 + ‖v‖) ^ 2 := by nlinarith [norm_nonneg v]
    calc (1 + ‖v‖ ^ 2) ^ 2 ≤ ((1 + ‖v‖) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
      _ = (1 + ‖v‖) ^ 4 := by ring
  have hxle : 1 + ‖x‖ ≤ 1 + ‖((x, v) : Phase)‖ := by
    have hv' : ‖x‖ ≤ ‖((x, v) : Phase)‖ := by rw [Prod.norm_def]; exact le_max_left _ _
    linarith
  have hvle : 1 + ‖v‖ ≤ 1 + ‖((x, v) : Phase)‖ := by
    have hx' : ‖v‖ ≤ ‖((x, v) : Phase)‖ := by rw [Prod.norm_def]; exact le_max_right _ _
    linarith
  have hprod : ((1 + ‖x‖) ^ 4) * ((1 + ‖v‖) ^ 4) ≤ (1 + ‖((x, v) : Phase)‖) ^ 8 := by
    have h1 : (1 + ‖x‖) ^ 4 ≤ (1 + ‖((x, v) : Phase)‖) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hxle 4
    have h2 : (1 + ‖v‖) ^ 4 ≤ (1 + ‖((x, v) : Phase)‖) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hvle 4
    calc ((1 + ‖x‖) ^ 4) * ((1 + ‖v‖) ^ 4)
        ≤ ((1 + ‖((x, v) : Phase)‖) ^ 4) * ((1 + ‖((x, v) : Phase)‖) ^ 4) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (1 + ‖((x, v) : Phase)‖) ^ 8 := by ring
  have hprod2 : (1 + ‖x‖ ^ 2) ^ 2 * (1 + ‖v‖ ^ 2) ^ 2 ≤
      (1 + ‖((x, v) : Phase)‖) ^ 8 := by
    have h1 : (1 + ‖x‖ ^ 2) ^ 2 * (1 + ‖v‖ ^ 2) ^ 2 ≤
        ((1 + ‖x‖) ^ 4) * ((1 + ‖v‖) ^ 4) :=
      mul_le_mul hx hv (by positivity) (by positivity)
    exact le_trans h1 hprod
  have hbig : (1 + ‖x‖ ^ 2) ^ 2 * (1 + ‖v‖ ^ 2) ^ 2 * F N t (x, v) ≤ C := by
    have hle := mul_le_mul_of_nonneg_right hprod2 hnn
    calc (1 + ‖x‖ ^ 2) ^ 2 * (1 + ‖v‖ ^ 2) ^ 2 * F N t (x, v)
        ≤ (1 + ‖((x, v) : Phase)‖) ^ 8 * F N t (x, v) := by
          simpa [mul_assoc] using hle
      _ ≤ C := h
  have hpx : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hpv : 0 < 1 + ‖v‖ ^ 2 := by positivity
  have hdiv : F N t (x, v) ≤
      C / ((1 + ‖x‖ ^ 2) ^ 2 * (1 + ‖v‖ ^ 2) ^ 2) := by
    rw [le_div_iff₀ (mul_pos (pow_pos hpx 2) (pow_pos hpv 2))]
    simpa [mul_comm, mul_assoc, mul_left_comm] using hbig
  calc F N t (x, v) ≤ C / ((1 + ‖x‖ ^ 2) ^ 2 * (1 + ‖v‖ ^ 2) ^ 2) := hdiv
    _ = C * (((1 + ‖x‖ ^ 2) ^ 2)⁻¹ * ((1 + ‖v‖ ^ 2) ^ 2)⁻¹) := by
        rw [div_eq_mul_inv, mul_inv]
    _ = C * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by
        rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
          RieszChaos.Proofs.pr_rpow_neg_nat hpx 2,
          RieszChaos.Proofs.pr_rpow_neg_nat hpv 2]
        ring

/-- Velocity decay of `F N`, uniform in `N ≥ 1`. -/
lemma mixture_F_velocity_decay {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ} {G : Phase → ℝ}
    (hflat : FlatProfile α T g)
    (hchar : IsVlasovCharacteristicFamily α T g Φ)
    (hGdec : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Phase,
      (1 + ‖w‖) ^ k * |G w| ≤ C)
    (hfgrow : ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ t ∈ profileTimeInterval T, ∀ w : Phase,
      ‖Φ t 0 w‖ ≤ Cf * (1 + ‖w‖))
    (hnonneg : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 ≤ g t z)
    (hGpos : ∀ z : Phase, 0 ≤ G z)
    (hF : ∀ (N : ℕ) (t : ℝ) (z : Phase), t ∈ profileTimeInterval T →
      F N t z = (1 - mixWeight N) * g t z + mixWeight N * mixComp G Φ t z) :
    ∃ M0 : ℝ, 0 ≤ M0 ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ t ∈ profileTimeInterval T, ∀ x v : Pos,
        F N t (x, v) ≤ M0 * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := mixture_F_decay hflat hchar hGdec hfgrow hnonneg hGpos hF 8
  refine ⟨C, hC0, ?_⟩
  intro N hN t ht x v
  have h := hC N hN t ht (x, v)
  have hnn := mixture_F_nonneg hnonneg hGpos hF N ht (x, v)
  rw [abs_of_nonneg hnn] at h
  have hvle : 1 + ‖v‖ ≤ 1 + ‖((x, v) : Phase)‖ := by
    have hx : ‖v‖ ≤ ‖((x, v) : Phase)‖ := by rw [Prod.norm_def]; exact le_max_right _ _
    linarith
  have hpow : (1 + ‖((x, v) : Phase)‖) ^ 8 * F N t (x, v) ≤ C := h
  have hlow : (1 + ‖v‖) ^ 8 ≤ (1 + ‖((x, v) : Phase)‖) ^ 8 :=
    pow_le_pow_left₀ (by positivity) hvle 8
  have hbound : (1 + ‖v‖) ^ 8 * F N t (x, v) ≤ C :=
    le_trans (mul_le_mul_of_nonneg_right hlow hnn) hpow
  have hposv : 0 < 1 + ‖v‖ := by positivity
  have hposq : 0 < 1 + ‖v‖ ^ 2 := by positivity
  have h1 : F N t (x, v) ≤ C / (1 + ‖v‖) ^ 8 := by
    rw [le_div_iff₀ (pow_pos hposv 8)]
    simpa [mul_comm] using hbound
  have h2 : (1 + ‖v‖ ^ 2) ^ 4 ≤ (1 + ‖v‖) ^ 8 := by
    have hsq : 1 + ‖v‖ ^ 2 ≤ (1 + ‖v‖) ^ 2 := by nlinarith [norm_nonneg v]
    calc (1 + ‖v‖ ^ 2) ^ 4 ≤ ((1 + ‖v‖) ^ 2) ^ 4 :=
          pow_le_pow_left₀ (by positivity) hsq 4
      _ = (1 + ‖v‖) ^ 8 := by ring
  have h3 : C / (1 + ‖v‖) ^ 8 ≤ C * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) := by
    rw [show (-(4 : ℝ)) = -((4 : ℕ) : ℝ) by norm_num,
      RieszChaos.Proofs.pr_rpow_neg_nat hposq 4]
    rw [div_eq_mul_inv]
    have hinv : ((1 + ‖v‖) ^ 8)⁻¹ ≤ (((1 + ‖v‖ ^ 2) ^ 4)⁻¹) := by
      exact inv_anti₀ (pow_pos hposq 4) h2
    exact mul_le_mul_of_nonneg_left hinv hC0
  exact le_trans h1 h3


/-- A uniform sup bound on `F N t` for `N ≥ 1`. -/
lemma mixture_F_sup_bound {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ} {G : Phase → ℝ}
    (hflat : FlatProfile α T g)
    (hchar : IsVlasovCharacteristicFamily α T g Φ)
    (hGdec : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Phase,
      (1 + ‖w‖) ^ k * |G w| ≤ C)
    (hfgrow : ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ t ∈ profileTimeInterval T, ∀ w : Phase,
      ‖Φ t 0 w‖ ≤ Cf * (1 + ‖w‖))
    (hnonneg : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 ≤ g t z)
    (hGpos : ∀ z : Phase, 0 ≤ G z)
    (hF : ∀ (N : ℕ) (t : ℝ) (z : Phase), t ∈ profileTimeInterval T →
      F N t z = (1 - mixWeight N) * g t z + mixWeight N * mixComp G Φ t z) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ t ∈ profileTimeInterval T, ∀ z : Phase, F N t z ≤ M := by
  obtain ⟨C, hC0, hC⟩ := mixture_F_decay hflat hchar hGdec hfgrow hnonneg hGpos hF 0
  refine ⟨C, hC0, fun N hN t ht z => ?_⟩
  have h := hC N hN t ht z
  have hnn := mixture_F_nonneg hnonneg hGpos hF N ht z
  rw [pow_zero, one_mul, abs_of_nonneg hnn] at h
  exact h

/-- Integrability in the velocity variable of each spatial slice of `F N`. -/
lemma mixture_F_slice_integrable {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ} {G : Phase → ℝ}
    (hflat : FlatProfile α T g)
    (hchar : IsVlasovCharacteristicFamily α T g Φ) (hGcont : Continuous G)
    (hGdec : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Phase,
      (1 + ‖w‖) ^ k * |G w| ≤ C)
    (hfgrow : ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ t ∈ profileTimeInterval T, ∀ w : Phase,
      ‖Φ t 0 w‖ ≤ Cf * (1 + ‖w‖))
    (hnonneg : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 ≤ g t z)
    (hGpos : ∀ z : Phase, 0 ≤ G z)
    (hF : ∀ (N : ℕ) (t : ℝ) (z : Phase), t ∈ profileTimeInterval T →
      F N t z = (1 - mixWeight N) * g t z + mixWeight N * mixComp G Φ t z)
    (N : ℕ) (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ profileTimeInterval T) (x : Pos) :
    Integrable (fun v : Pos => F N t (x, v)) (volume : Measure Pos) := by
  obtain ⟨M0, hM00, hvel⟩ :=
    mixture_F_velocity_decay hflat hchar hGdec hfgrow hnonneg hGpos hF
  have hmeas : Measurable (fun v : Pos => F N t (x, v)) :=
    (mixture_F_measurable hflat hchar hGcont hF N ht).comp
      (measurable_const.prodMk measurable_id)
  have hmaj : Integrable (fun v : Pos => M0 * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ))
      (volume : Measure Pos) :=
    (RieszChaos.ProofsB.integrable_one_add_norm_sq_rpow_neg (p := 4) (by norm_num)).const_mul M0
  refine hmaj.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards with v
  rw [Real.norm_eq_abs, abs_of_nonneg (mixture_F_nonneg hnonneg hGpos hF N ht (x, v))]
  exact hvel N hN t ht x v

/-- Pushforward of the mixture law from time `0` along the profile flow. -/
lemma mixture_measurePreserving_zero {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ} {G : Phase → ℝ}
    (hα : IsRieszExponent α) (hflat : FlatProfile α T g)
    (hframe : IsVlasovFrame α T g Φ)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T g)) Φ)
    (hGcont : Continuous G)
    (hF : ∀ (N : ℕ) (t : ℝ) (z : Phase), t ∈ profileTimeInterval T →
      F N t z = (1 - mixWeight N) * g t z + mixWeight N * mixComp G Φ t z)
    (N : ℕ) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    MeasurePreserving (fun z => Φ t 0 z) (vlasovMeasure (F N) 0) (vlasovMeasure (F N) t) := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hflat.hT]⟩
  exact mixture_measurePreserving hα hflat hframe hclamped hGcont hF N h0 ht

/-- Backward pushforward of the mixture law from time `s` to time `0`. -/
lemma mixture_measurePreserving_backward_zero {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ} {G : Phase → ℝ}
    (hα : IsRieszExponent α) (hflat : FlatProfile α T g)
    (hframe : IsVlasovFrame α T g Φ)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T g)) Φ)
    (hGcont : Continuous G)
    (hF : ∀ (N : ℕ) (t : ℝ) (z : Phase), t ∈ profileTimeInterval T →
      F N t z = (1 - mixWeight N) * g t z + mixWeight N * mixComp G Φ t z)
    (N : ℕ) {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    MeasurePreserving (fun z => Φ 0 s z) (vlasovMeasure (F N) s)
      (vlasovMeasure (F N) 0) := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hflat.hT]⟩
  exact mixture_measurePreserving hα hflat hframe hclamped hGcont hF N hs h0

/-- Backward change of variables along the profile flow for the mixture law. -/
lemma mixture_integral_comp_flow_backward {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ} {G : Phase → ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hα : IsRieszExponent α) (hflat : FlatProfile α T g)
    (hframe : IsVlasovFrame α T g Φ)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T g)) Φ)
    (hGcont : Continuous G)
    (hF : ∀ (N : ℕ) (t : ℝ) (z : Phase), t ∈ profileTimeInterval T →
      F N t z = (1 - mixWeight N) * g t z + mixWeight N * mixComp G Φ t z)
    (N : ℕ) {s : ℝ} (hs : s ∈ profileTimeInterval T) {φ : Phase → E}
    (hφ : AEStronglyMeasurable φ (vlasovMeasure (F N) 0)) :
    ∫ z, φ (Φ 0 s z) ∂(vlasovMeasure (F N) s) =
      ∫ y, φ y ∂(vlasovMeasure (F N) 0) := by
  have hmp := mixture_measurePreserving_backward_zero hα hflat hframe hclamped hGcont hF N hs
  rw [← hmp.map_eq]
  exact (integral_map hmp.measurable.aemeasurable (by rwa [hmp.map_eq])).symm

end RieszChaos.ProofsB.MixAdapters
