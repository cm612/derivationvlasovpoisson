module
public import RepulsiveChaos.Final.Proofs.LikelihoodPrep
public import CoulombCutoff.Infra.Probability.Entropy

@[expose] public section
namespace RepulsiveChaos.FinalProofs
open MeasureTheory InformationTheory Set Filter Topology Classical
open scoped ENNReal

/-- Measurability of each density slice in the padded window. -/
theorem densitySlice_measurable {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad Cd cd f) {t : ℝ} (ht : t ∈ paddedWindow T pad) :
    Measurable (f t) := by
  have hh := hf.smooth.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
    (show MapsTo (fun z : Phase => (t,z)) (univ : Set Phase) (paddedWindow T pad ×ˢ univ) from
      fun z _ => ⟨ht,mem_univ _⟩)
  exact (continuousOn_univ.mp hh).measurable

theorem productLaw_probability {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad Cd cd f) {t : ℝ} (ht : t ∈ Icc 0 T) (N : ℕ) :
    IsProbabilityMeasure (productLaw f t N) := by
  haveI : IsProbabilityMeasure (markLaw f t) := (markLaw_facts hf t (stop_padded hf ht)).1
  rw [(markLaw_facts hf t (stop_padded hf ht)).2 N]
  infer_instance

theorem referenceLaw_withDensity {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad Cd cd f) {t : ℝ} (ht : t ∈ Icc 0 T) (N : ℕ) :
    productLaw f t N = (volume : Measure (Config N)).withDensity
      (fun Z => ∏ i, ENNReal.ofReal (f t (Z i))) := by
  exact CoulombCutoff.initialLaw_eq_withDensity (densitySlice_measurable hf (stop_padded hf ht))

theorem likelihood_integrable (δ σ T pad Cd cd : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < 1)
    {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad Cd cd f) {N : ℕ} (hN : 1 ≤ N) :
    ∀ t ∈ Icc 0 T, Integrable (likelihood δ σ f t) (productLaw f 0 N) := by
  intro t ht
  haveI : IsProbabilityMeasure (productLaw f 0 N) := productLaw_probability hf ⟨le_rfl,hf.T_pos.le⟩ N
  obtain ⟨_,_,L,hLm,hLe⟩ := stop_likelihood_regular (δ:=δ) hf hN hσ hσ'
  have hmeas : Measurable (likelihood (N:=N) δ σ f t) := by
    have he : likelihood (N:=N) δ σ f t = fun Z => L (t,Z) := funext (fun Z => (hLe t ht Z).symm)
    rw [he]
    exact hLm.comp (measurable_const.prodMk measurable_id)
  obtain ⟨B,hB,hcap⟩ := likelihood_identity δ σ T pad Cd cd hδ hδ' hσ hσ'
  have hb : ∀ Z : Config N, ‖likelihood δ σ f t Z‖ ≤ B*(N:ℝ)*(coreRadius δ N)⁻¹^2*t := by
    intro Z
    rw [Real.norm_eq_abs]
    exact (hcap f hf N hN).2.2.2 Z t ht
  exact (integrable_const _).mono' hmeas.aestronglyMeasurable (Eventually.of_forall hb)

theorem particleLaw_ratio_density (δ σ T pad Cd cd : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (hσ : 0 < σ) (hσ' : σ < 1)
    {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad Cd cd f) {N : ℕ} (hN : 1 ≤ N)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∃ g : Config N → ℝ, Measurable g ∧ (∀ Z, 0 < g Z) ∧
      ∫⁻ Z, ENNReal.ofReal (g Z) ∂(productLaw f t N) = 1 ∧
      particleLaw (N := N) δ σ f t = (productLaw f t N).withDensity (fun Z => ENNReal.ofReal (g Z)) ∧
      ∀ Z ∈ goodInitial δ σ, Real.log (g (particleFlow δ σ t Z)) = likelihood δ σ f t Z := by
  have hf0 := stop_padded hf ⟨le_rfl,hf.T_pos.le⟩
  have hft := stop_padded hf ht
  have hfm := densitySlice_measurable hf hft
  have hden := particleLaw_density (δ:=δ) hN hσ hσ' hf
  haveI : IsProbabilityMeasure (particleLaw (N:=N) δ σ f t) := hden.2.1 t
  have hgood := goodInitial_characterize (N:=N) (δ:=δ) hN hσ hσ'
  let F := particleDensity (N:=N) δ σ f t
  let r := referenceDensity (N:=N) f t
  let g : Config N → ℝ := fun Z => if Z ∈ goodInitial δ σ then F Z/r Z else 1
  have hFm : Measurable F := hden.1.comp (measurable_const.prodMk measurable_id)
  have hrm : Measurable r := Finset.measurable_prod _ (fun i _ => hfm.comp (measurable_pi_apply i))
  have hrpos (Z : Config N) : 0 < r Z := Finset.prod_pos (fun i _ => hf.positive t hft _)
  have hFpos (Z : Config N) (hZ : Z ∈ goodInitial δ σ) : 0 < F Z := by
    unfold F particleDensity
    rw [if_pos hZ]
    exact Finset.prod_pos (fun i _ => hf.positive 0 hf0 _)
  have hgm : Measurable g := Measurable.ite hgood.2.1 (hFm.div hrm) measurable_const
  have hgpos (Z : Config N) : 0 < g Z := by
    unfold g
    split_ifs with hZ
    · exact div_pos (hFpos Z hZ) (hrpos Z)
    · norm_num
  have hR := referenceLaw_withDensity hf ht N
  have hρm : Measurable (fun Z : Config N => ∏ i, ENNReal.ofReal (f t (Z i))) :=
    Finset.measurable_prod _ (fun i _ => (ENNReal.measurable_ofReal.comp hfm).comp (measurable_pi_apply i))
  have hgm' : Measurable (fun Z => ENNReal.ofReal (g Z)) := ENNReal.measurable_ofReal.comp hgm
  have hLaw : particleLaw (N:=N) δ σ f t =
      (productLaw f t N).withDensity (fun Z => ENNReal.ofReal (g Z)) := by
    rw [hden.2.2.1 t,hR,← withDensity_mul _ hρm hgm']
    apply withDensity_congr_ae
    have hgae : ∀ᵐ Z : Config N ∂volume, Z ∈ goodInitial δ σ := by
      rw [ae_iff]
      exact hgood.2.2.1
    filter_upwards [hgae] with Z hZ
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (hf.positive t hft _).le),
      ← ENNReal.ofReal_mul (Finset.prod_nonneg (fun i _ => (hf.positive t hft _).le))]
    change ENNReal.ofReal (F Z) = ENNReal.ofReal (r Z*g Z)
    unfold g
    rw [if_pos hZ,mul_div_cancel₀ _ (hrpos Z).ne']
  have hmass : ∫⁻ Z, ENNReal.ofReal (g Z) ∂(productLaw f t N) = 1 := by
    have he : (∫⁻ Z, ENNReal.ofReal (g Z) ∂(productLaw f t N)) =
        ((productLaw f t N).withDensity (fun Z => ENNReal.ofReal (g Z))) univ := by
      rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    rw [he,← hLaw]
    exact measure_univ
  refine ⟨g,hgm,hgpos,hmass,hLaw,?_⟩
  intro Z hZ
  have hFlow := particleFlow_facts (δ:=δ) (N:=N) hN hσ hσ'
  have hZF := (hFlow.2.2.2.2.1 t Z).mpr hZ
  unfold g likelihood
  rw [if_pos hZF,if_pos hZ,Real.log_div (hFpos _ hZF).ne' (hrpos _).ne']

theorem integral_log_ratio_eq (δ σ T pad Cd cd : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (hσ : 0 < σ) (hσ' : σ < 1)
    {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad Cd cd f) {N : ℕ} (hN : 1 ≤ N)
    {t : ℝ} (ht : t ∈ Icc 0 T)
    (g : Config N → ℝ) (hg : Measurable g)
    (hgl : ∀ Z ∈ goodInitial δ σ, Real.log (g (particleFlow δ σ t Z)) = likelihood δ σ f t Z) :
    Integrable (fun Z => Real.log (g Z)) (particleLaw (N := N) δ σ f t) ∧
      ∫ Z, Real.log (g Z) ∂(particleLaw (N := N) δ σ f t) =
        ∫ Z, likelihood δ σ f t Z ∂(productLaw f 0 N) := by
  have hR := referenceLaw_withDensity hf ⟨le_rfl,hf.T_pos.le⟩ N
  have hac : productLaw f 0 N ≪ volume := by rw [hR]; exact withDensity_absolutelyContinuous _ _
  have hgood := goodInitial_characterize (δ:=δ) (N:=N) hN hσ hσ'
  have hgae : ∀ᵐ Z : Config N ∂volume, Z ∈ goodInitial δ σ := by
    rw [ae_iff]; exact hgood.2.2.1
  have hgae' : ∀ᵐ Z : Config N ∂productLaw f 0 N, Z ∈ goodInitial δ σ := hac.ae_le hgae
  have heq : (fun Z => Real.log (g (particleFlow δ σ t Z))) =ᵐ[productLaw f 0 N] likelihood δ σ f t :=
    hgae'.mono (fun Z hZ => hgl Z hZ)
  have hflow := particleFlow_facts (δ:=δ) (N:=N) hN hσ hσ'
  have hfm : Measurable (particleFlow (N:=N) δ σ t) := hflow.1.comp (measurable_const.prodMk measurable_id)
  have hlogm : Measurable (fun Z => Real.log (g Z)) := Real.measurable_log.comp hg
  have hi := likelihood_integrable δ σ T pad Cd cd hδ hδ' hσ hσ' hf hN t ht
  refine ⟨?_,?_⟩
  · unfold particleLaw
    exact (integrable_map_measure hlogm.aestronglyMeasurable hfm.aemeasurable).mpr (hi.congr heq.symm)
  · unfold particleLaw
    rw [integral_map hfm.aemeasurable hlogm.aestronglyMeasurable]
    exact integral_congr_ae heq

theorem entropy_likelihood_identity_assembly {δ σ T pad Cdata cdata : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad Cdata cdata f)
    {N : ℕ} (hN : 1 ≤ N) :
    ∀ t ∈ Icc 0 T,
      Integrable (likelihood δ σ f t) (productLaw f 0 N) ∧
      klDiv (particleLaw (N := N) δ σ f t) (productLaw f t N) =
        ENNReal.ofReal (∫ Z, likelihood δ σ f t Z ∂productLaw f 0 N) := by
  intro t ht
  have hσ1 : σ < 1 := by linarith
  haveI := productLaw_probability hf ht N
  obtain ⟨g,hgm,hgpos,hmass,hLaw,hgl⟩ :=
    particleLaw_ratio_density δ σ T pad Cdata cdata hδ hδ' hσ hσ1 hf hN ht
  obtain ⟨hi,he⟩ := integral_log_ratio_eq δ σ T pad Cdata cdata hδ hδ' hσ hσ1 hf hN ht g hgm hgl
  refine ⟨likelihood_integrable δ σ T pad Cdata cdata hδ hδ' hσ hσ1 hf hN t ht,?_⟩
  rw [hLaw] at hi
  rw [hLaw,CoulombCutoff.klDiv_withDensity_eq_integral_log (productLaw f t N) g hgm hgpos hmass hi,
    ← hLaw,he]

end RepulsiveChaos.FinalProofs
