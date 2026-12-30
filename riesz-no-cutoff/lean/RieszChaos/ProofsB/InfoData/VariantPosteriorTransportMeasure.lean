module

public import RieszChaos.ProofsB.InfoData.VariantFlowMod
public import RieszChaos.Information.PosteriorMeasure

/-! # Posterior estimates for a general Riesz flow

Adapted from the corresponding posterior lemmas in Information and Proofs.
Only the measurable, volume-preserving flow and its inverse are used.
-/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter Matrix
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder Topology


/-- Only the inverse and volume-preserving properties enter the posterior comparison. -/
structure W1PosteriorMeasureFlow {N : ℕ} (S : ℝ → Config N → Config N) : Prop where
  measurable : ∀ t,Measurable (S t)
  volume_preserving : ∀ t,MeasurePreserving (S t) (volume : Measure (Config N)) volume
  inverse : ∀ t Z,S (-t) (S t Z)=Z
  right_inverse : ∀ t Z,S t (S (-t) Z)=Z

theorem w1_variant_posterior_measure_flow {N : ℕ} {α ρ : ℝ} {χ : ℝ → ℝ}
    {S : ℝ → Config N → Config N} (hS : IsVariantRieszParticleFlow α ρ χ S) :
    W1PosteriorMeasureFlow (w1_variantFlowMod ρ S) := by
  obtain ⟨hm,_,hv,hi,hj,_⟩ := w1_variantFlowMod_props hS
  exact ⟨hm,hv,hi,hj⟩

theorem w1_transport_particleLaw_density {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : W1PosteriorMeasureFlow S) {fin : Phase → ℝ} (hfin : Measurable fin)
    (hnn : ∀ z,0 ≤ fin z) (t : ℝ) :
    particleLaw S fin t = (volume : Measure (Config N)).withDensity
      (fun Z=>ENNReal.ofReal (jointDensity S fin t Z)) :=
  particleLaw_eq_withDensity_jointDensity S hfin hnn t (hS.inverse t) (hS.right_inverse t)
    (hS.measurable (-t)) (hS.volume_preserving t)

noncomputable def w1transportFullDensity {ell N : ℕ}
    (S : ℝ → Config N → Config N) (D : ParameterizedLaw ell) (t : ℝ)
    (η : ParameterSpace ell) (Z : Config N) : ENNReal :=
  ENNReal.ofReal (jointDensity S (D.f0 η) t Z)

noncomputable def w1transportFDensity {ell N k : ℕ} (hk : k ≤ N)
    (S : ℝ → Config N → Config N) (D : ParameterizedLaw ell) (t : ℝ)
    (η : ParameterSpace ell) (Y : Config k) : ENNReal :=
  ∫⁻ W : Config (N-k),w1transportFullDensity S D t η ((configSplitEquiv hk).symm (Y,W)) ∂volume

lemma w1_transport_measurable_FDensity_fixed {ell N k : ℕ} (hk : k ≤ N)
    {S : ℝ → Config N → Config N} {D : ParameterizedLaw ell} {t : ℝ}
    {η : ParameterSpace ell} (hfull : Measurable (w1transportFullDensity S D t η)) :
    Measurable (w1transportFDensity hk S D t η) := by
  haveI : SigmaFinite (volume : Measure (Config (N-k))) := sigmaFinite_volume_config (N-k)
  exact Measurable.lintegral_prod_right' (ν:=(volume : Measure (Config (N-k))))
    (hfull.comp ((configSplitEquiv hk).symm.measurable))

lemma w1_transport_FullDensity_measurable_on_box {ell N : ℕ} {a : ℝ}
    {D : ParameterizedLaw ell} {S : ℝ  →  Config N  →  Config N} {t : ℝ}
    (hS : W1PosteriorMeasureFlow S)
    (hf0 : JointMeasurableOnDoubledBox D.f0 a) :
    Measurable (fun p : (doubledParameterBox a ell) × Config N =>
      w1transportFullDensity S D t (p.1 : ParameterSpace ell) p.2) := by
  have hmod : Measurable (S (-t)) :=
    hS.measurable (-t)
  have hprod : Measurable (fun p : (doubledParameterBox a ell) × Config N =>
      jointDensity S (D.f0 (p.1 : ParameterSpace ell)) t p.2) := by
    refine Finset.measurable_prod Finset.univ fun i _ => ?_
    have hcoord : Measurable (fun p : (doubledParameterBox a ell) × Config N =>
        ((S (-t)) p.2) i) :=
      (measurable_pi_apply i).comp (hmod.comp measurable_snd)
    have hpair : Measurable (fun p : (doubledParameterBox a ell) × Config N =>
        (p.1, ((S (-t)) p.2) i)) :=
      measurable_fst.prodMk hcoord
    exact (hf0.comp hpair)
  simpa [w1transportFullDensity, jointDensity] using hprod.ennreal_ofReal

lemma w1_transport_measurable_FullDensity_fixed {ell N : ℕ}
    {S : ℝ  →  Config N  →  Config N} (hS : W1PosteriorMeasureFlow S)
    {D : ParameterizedLaw ell} {t : ℝ} {η : ParameterSpace ell}
    (hfin : Measurable (D.f0 η)) :
    Measurable (w1transportFullDensity S D t η) := by
  have hmod : Measurable (S (-t)) :=
    hS.measurable (-t)
  have hprod : Measurable (fun Z : Config N =>
      jointDensity S (D.f0 η) t Z) := by
    refine Finset.measurable_prod Finset.univ fun i _ => ?_
    exact hfin.comp ((measurable_pi_apply i).comp (hmod.comp measurable_id))
  change Measurable (fun Z : Config N =>
    ENNReal.ofReal (jointDensity S (D.f0 η) t Z))
  exact hprod.ennreal_ofReal

lemma w1_transport_posteriorF_eq_withDensity {ell N k : ℕ} {hk : k  ≤  N}
    {S : ℝ  →  Config N  →  Config N} (hS : W1PosteriorMeasureFlow S)
    {D : ParameterizedLaw ell} {t : ℝ} {η : ParameterSpace ell}
    (hpos : ∀ z : Phase, 0  ≤  D.f0 η z)
    (hmeas : Measurable (D.f0 η)) :
    posteriorF hk S D t η =
      (volume : Measure (Config k)).withDensity (w1transportFDensity hk S D t η) := by
  have hfull_meas : Measurable (w1transportFullDensity S D t η) :=
    w1_transport_measurable_FullDensity_fixed hS hmeas
  have hfull_eq : (fun Z : Config N =>
      ENNReal.ofReal (jointDensity S (D.f0 η) t Z)) =
      w1transportFullDensity S D t η := rfl
  unfold posteriorF marginalLaw
  rw [w1_transport_particleLaw_density hS hmeas hpos t, hfull_eq]
  exact firstKMarginal_volume_withDensity hk hfull_meas

lemma w1_transport_FDensity_ae_ne_top {ell N k : ℕ} {hk : k  ≤  N}
    {S : ℝ  →  Config N  →  Config N} (hS : W1PosteriorMeasureFlow S)
    {D : ParameterizedLaw ell} {t : ℝ} {η : ParameterSpace ell}
    (hf0dens : IsPositiveProbabilityDensity (D.f0 η))
    (hmeas : Measurable (D.f0 η)) :
    ∀ᵐ Y : Config k ∂(volume : Measure (Config k)),
      w1transportFDensity hk S D t η Y ≠ ⊤ := by
  have hfull_meas : Measurable (w1transportFullDensity S D t η) :=
    w1_transport_measurable_FullDensity_fixed hS hmeas
  have hFmeas : Measurable (w1transportFDensity hk S D t η) :=
    w1_transport_measurable_FDensity_fixed hk hfull_meas
  have hFdens : posteriorF hk S D t η =
      (volume : Measure (Config k)).withDensity (w1transportFDensity hk S D t η) :=
    w1_transport_posteriorF_eq_withDensity (hk := hk) hS (fun z => (hf0dens.positive z).le) hmeas
  haveI : IsProbabilityMeasure (oneParticleMeasure (D.f0 η)) :=
    isProbabilityMeasure_oneParticleMeasure_of_density hf0dens
  haveI : IsProbabilityMeasure (posteriorF hk S D t η) :=
    isProbabilityMeasure_posteriorF (by infer_instance)
  have hInt_ne_top : ∫⁻ Y : Config k, w1transportFDensity hk S D t η Y ∂volume ≠ ⊤ := by
    have hwd := withDensity_apply (μ := (volume : Measure (Config k)))
      (w1transportFDensity hk S D t η) MeasurableSet.univ
    rw [setLIntegral_univ] at hwd
    rw [← hwd, ← hFdens, measure_univ]
    exact ENNReal.one_ne_top
  filter_upwards [ae_lt_top hFmeas hInt_ne_top] with Y hY
  exact hY.ne

lemma w1_transport_posteriorPointwiseAffinity_eq_densityIntegral {ell N k : ℕ} {hk : k  ≤  N}
    {S : ℝ  →  Config N  →  Config N} (hS : W1PosteriorMeasureFlow S)
    {D : ParameterizedLaw ell} {t : ℝ} {η : ParameterSpace ell}
    (hf0dens : IsPositiveProbabilityDensity (D.f0 η))
    (hqtdens : IsPositiveProbabilityDensity (D.qt N t η))
    (hf0meas : Measurable (D.f0 η)) (hqtmeas : Measurable (D.qt N t η)) :
    posteriorPointwiseAffinity hk S D t η =
      ∫⁻ Y : Config k, ENNReal.ofReal (Real.sqrt
        ((w1transportFDensity hk S D t η Y).toReal *
         (posteriorQDensity D N k t η Y).toReal)) ∂(volume : Measure (Config k)) := by
  have hF_eq := w1_transport_posteriorF_eq_withDensity (hk := hk) (t := t) hS (fun z => (hf0dens.positive z).le) hf0meas
  have hQ_eq := posteriorQ_eq_withDensity (D := D) (N := N) (k := k) (t := t) (η := η) hqtmeas
  have hfull_meas : Measurable (w1transportFullDensity S D t η) :=
    w1_transport_measurable_FullDensity_fixed hS hf0meas
  have hFmeas : Measurable (w1transportFDensity hk S D t η) :=
    w1_transport_measurable_FDensity_fixed hk hfull_meas
  have hQmeas : Measurable (posteriorQDensity D N k t η) :=
    measurable_posteriorQDensity_fixed hqtmeas
  have hFtop := w1_transport_FDensity_ae_ne_top (hk := hk) (t := t) hS hf0dens hf0meas
  have hQtop : ∀ᵐ Y : Config k ∂(volume : Measure (Config k)),
      posteriorQDensity D N k t η Y ≠ ⊤ :=
    Eventually.of_forall fun Y => posteriorQDensity_ne_top Y
  haveI : SigmaFinite (volume : Measure (Config k)) := sigmaFinite_volume_config k
  unfold posteriorPointwiseAffinity
  rw [hF_eq, hQ_eq]
  exact measureAffinity_withDensity (volume : Measure (Config k)) hFmeas hQmeas hFtop hQtop

end RieszChaos.ProofsB
