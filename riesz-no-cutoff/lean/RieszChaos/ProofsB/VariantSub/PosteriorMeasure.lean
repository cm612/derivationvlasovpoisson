module

public import RieszChaos.ProofsB.VariantSub.PosteriorFlow

public import RieszChaos.Information.PosteriorMeasure

/-! # Posterior estimates for a general Riesz flow

Adapted from the corresponding posterior lemmas in Information and Proofs.
Only the measurable, volume-preserving flow and its inverse are used.
-/

/-! The Team C posterior argument, with its precise flow interface valid also for positive cutoff radii. -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter Matrix
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder Topology



lemma variantSub_posteriorFullDensity_measurable_on_box {ell N : ℕ} {a : ℝ}
    {D : ParameterizedLaw ell} {S : ℝ → Config N → Config N} {t : ℝ}
    (hS : VariantPosteriorFlow S)
    (hf0 : JointMeasurableOnDoubledBox D.f0 a) :
    Measurable (fun p : (doubledParameterBox a ell) × Config N =>
      posteriorFullDensity S D t (p.1 : ParameterSpace ell) p.2) := by
  have hmod : Measurable (collisionFreeFlowModification S (-t)) :=
    measurable_collisionFreeFlowModification S (-t) (hS.measurable (-t))
  have hprod : Measurable (fun p : (doubledParameterBox a ell) × Config N =>
      jointDensity (collisionFreeFlowModification S) (D.f0 (p.1 : ParameterSpace ell)) t p.2) := by
    refine Finset.measurable_prod Finset.univ fun i _ => ?_
    have hcoord : Measurable (fun p : (doubledParameterBox a ell) × Config N =>
        ((collisionFreeFlowModification S (-t)) p.2) i) :=
      (measurable_pi_apply i).comp (hmod.comp measurable_snd)
    have hpair : Measurable (fun p : (doubledParameterBox a ell) × Config N =>
        (p.1, ((collisionFreeFlowModification S (-t)) p.2) i)) :=
      measurable_fst.prodMk hcoord
    exact (hf0.comp hpair)
  simpa [posteriorFullDensity, jointDensity] using hprod.ennreal_ofReal

lemma variantSub_measurable_posteriorFullDensity_fixed {ell N : ℕ}
    {S : ℝ → Config N → Config N} (hS : VariantPosteriorFlow S)
    {D : ParameterizedLaw ell} {t : ℝ} {η : ParameterSpace ell}
    (hfin : Measurable (D.f0 η)) :
    Measurable (posteriorFullDensity S D t η) := by
  have hmod : Measurable (collisionFreeFlowModification S (-t)) :=
    measurable_collisionFreeFlowModification S (-t) (hS.measurable (-t))
  have hprod : Measurable (fun Z : Config N =>
      jointDensity (collisionFreeFlowModification S) (D.f0 η) t Z) := by
    refine Finset.measurable_prod Finset.univ fun i _ => ?_
    exact hfin.comp ((measurable_pi_apply i).comp (hmod.comp measurable_id))
  change Measurable (fun Z : Config N =>
    ENNReal.ofReal (jointDensity (collisionFreeFlowModification S) (D.f0 η) t Z))
  exact hprod.ennreal_ofReal

lemma variantSub_posteriorF_eq_withDensity {ell N k : ℕ} {hk : k ≤ N}
    {S : ℝ → Config N → Config N} (hS : VariantPosteriorFlow S)
    {D : ParameterizedLaw ell} {t : ℝ} {η : ParameterSpace ell}
    (hpos : ∀ z : Phase, 0 ≤ D.f0 η z)
    (hmeas : Measurable (D.f0 η)) :
    posteriorF hk S D t η =
      (volume : Measure (Config k)).withDensity (posteriorFDensity hk S D t η) := by
  have hfull_meas : Measurable (posteriorFullDensity S D t η) :=
    variantSub_measurable_posteriorFullDensity_fixed hS hmeas
  have hfull_eq : (fun Z : Config N =>
      ENNReal.ofReal (jointDensity (collisionFreeFlowModification S) (D.f0 η) t Z)) =
      posteriorFullDensity S D t η := rfl
  unfold posteriorF marginalLaw
  rw [hS.density hmeas hpos t, hfull_eq]
  exact firstKMarginal_volume_withDensity hk hfull_meas

lemma variantSub_posteriorFDensity_ae_ne_top {ell N k : ℕ} {hk : k ≤ N}
    {S : ℝ → Config N → Config N} (hS : VariantPosteriorFlow S)
    {D : ParameterizedLaw ell} {t : ℝ} {η : ParameterSpace ell}
    (hf0dens : IsPositiveProbabilityDensity (D.f0 η))
    (hmeas : Measurable (D.f0 η)) :
    ∀ᵐ Y : Config k ∂(volume : Measure (Config k)),
      posteriorFDensity hk S D t η Y ≠ ⊤ := by
  have hfull_meas : Measurable (posteriorFullDensity S D t η) :=
    variantSub_measurable_posteriorFullDensity_fixed hS hmeas
  have hFmeas : Measurable (posteriorFDensity hk S D t η) :=
    measurable_posteriorFDensity_fixed hk hfull_meas
  have hFdens : posteriorF hk S D t η =
      (volume : Measure (Config k)).withDensity (posteriorFDensity hk S D t η) :=
    variantSub_posteriorF_eq_withDensity (hk := hk) hS (fun z => (hf0dens.positive z).le) hmeas
  haveI : IsProbabilityMeasure (oneParticleMeasure (D.f0 η)) :=
    isProbabilityMeasure_oneParticleMeasure_of_density hf0dens
  haveI : IsProbabilityMeasure (posteriorF hk S D t η) :=
    isProbabilityMeasure_posteriorF (by infer_instance)
  have hInt_ne_top : ∫⁻ Y : Config k, posteriorFDensity hk S D t η Y ∂volume ≠ ⊤ := by
    have hwd := withDensity_apply (μ := (volume : Measure (Config k)))
      (posteriorFDensity hk S D t η) MeasurableSet.univ
    rw [setLIntegral_univ] at hwd
    rw [← hwd, ← hFdens, measure_univ]
    exact ENNReal.one_ne_top
  filter_upwards [ae_lt_top hFmeas hInt_ne_top] with Y hY
  exact hY.ne

lemma variantSub_posteriorPointwiseAffinity_eq_densityIntegral {ell N k : ℕ} {hk : k ≤ N}
    {S : ℝ → Config N → Config N} (hS : VariantPosteriorFlow S)
    {D : ParameterizedLaw ell} {t : ℝ} {η : ParameterSpace ell}
    (hf0dens : IsPositiveProbabilityDensity (D.f0 η))
    (hqtdens : IsPositiveProbabilityDensity (D.qt N t η))
    (hf0meas : Measurable (D.f0 η)) (hqtmeas : Measurable (D.qt N t η)) :
    posteriorPointwiseAffinity hk S D t η =
      ∫⁻ Y : Config k, ENNReal.ofReal (Real.sqrt
        ((posteriorFDensity hk S D t η Y).toReal *
         (posteriorQDensity D N k t η Y).toReal)) ∂(volume : Measure (Config k)) := by
  have hF_eq := variantSub_posteriorF_eq_withDensity (hk := hk) (t := t) hS (fun z => (hf0dens.positive z).le) hf0meas
  have hQ_eq := posteriorQ_eq_withDensity (D := D) (N := N) (k := k) (t := t) (η := η) hqtmeas
  have hfull_meas : Measurable (posteriorFullDensity S D t η) :=
    variantSub_measurable_posteriorFullDensity_fixed hS hf0meas
  have hFmeas : Measurable (posteriorFDensity hk S D t η) :=
    measurable_posteriorFDensity_fixed hk hfull_meas
  have hQmeas : Measurable (posteriorQDensity D N k t η) :=
    measurable_posteriorQDensity_fixed hqtmeas
  have hFtop := variantSub_posteriorFDensity_ae_ne_top (hk := hk) (t := t) hS hf0dens hf0meas
  have hQtop : ∀ᵐ Y : Config k ∂(volume : Measure (Config k)),
      posteriorQDensity D N k t η Y ≠ ⊤ :=
    Eventually.of_forall fun Y => posteriorQDensity_ne_top Y
  haveI : SigmaFinite (volume : Measure (Config k)) := sigmaFinite_volume_config k
  unfold posteriorPointwiseAffinity
  rw [hF_eq, hQ_eq]
  exact measureAffinity_withDensity (volume : Measure (Config k)) hFmeas hQmeas hFtop hQtop

end RieszChaos.ProofsB
