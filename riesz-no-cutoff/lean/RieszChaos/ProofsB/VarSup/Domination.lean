module

public import RieszChaos.Information.PosteriorMeasure

/-! # Domination and density affinity for the transported particle law -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory
open scoped ENNReal

private theorem varSup_productDensity_meas {N : ℕ} {q : Phase → ℝ} (hmq : Measurable q) :
    Measurable (fun Z : Config N => ∏ i, ENNReal.ofReal (q (Z i))) :=
  Finset.measurable_prod _ (fun i _ => (hmq.comp (measurable_pi_apply i)).ennreal_ofReal)

theorem varSup_domination {α : ℝ} {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow α S) {f q : Phase → ℝ} (hf : IsPositiveProbabilityDensity f)
    (hq : IsPositiveProbabilityDensity q) (hmf : Measurable f) (hmq : Measurable q) (t : ℝ) :
    particleLaw S f t ≪ initialProductLaw q N := by
  rw [posterior_particleLaw_eq_withDensity_jointDensity_of_flow hS hmf
    (fun z => (hf.positive z).le) t, initialProductLaw, productMeasure_eq_withDensity hmq]
  refine (withDensity_absolutelyContinuous _ _).trans
    (withDensity_absolutelyContinuous' (varSup_productDensity_meas hmq).aemeasurable ?_)
  exact ae_of_all _ fun Z => Finset.prod_ne_zero_iff.mpr fun i _ =>
    (ENNReal.ofReal_pos.mpr (hq.positive (Z i))).ne'

theorem varSup_product_affinity {α : ℝ} {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow α S) {f q : Phase → ℝ} (hf : IsPositiveProbabilityDensity f)
    (_hq : IsPositiveProbabilityDensity q) (hmf : Measurable f) (hmq : Measurable q) (t : ℝ) :
    measureAffinity (particleLaw S f t) (initialProductLaw q N) =
      ∫⁻ x, ENNReal.ofReal (Real.sqrt (((particleLaw S f t).rnDeriv volume x).toReal *
        ((initialProductLaw q N).rnDeriv volume x).toReal)) ∂(volume : Measure (Config N)) := by
  let F (Z : Config N) := ENNReal.ofReal (jointDensity (collisionFreeFlowModification S) f t Z)
  let Q (Z : Config N) := ∏ i, ENNReal.ofReal (q (Z i))
  have hF : particleLaw S f t = volume.withDensity F :=
    posterior_particleLaw_eq_withDensity_jointDensity_of_flow hS hmf
      (fun z => (hf.positive z).le) t
  have hQ : initialProductLaw q N = volume.withDensity Q := productMeasure_eq_withDensity hmq
  have hmeasF : Measurable F := by
    unfold F jointDensity
    exact (Finset.measurable_prod _ fun i _ => hmf.comp
      ((measurable_pi_apply i).comp
        (measurable_collisionFreeFlowModification S (-t) (hS.measurable (-t))))).ennreal_ofReal
  have hmeasQ : Measurable Q := varSup_productDensity_meas hmq
  have htopF : ∀ᵐ Z ∂(volume : Measure (Config N)), F Z ≠ ⊤ :=
    ae_of_all _ (fun _ => ENNReal.ofReal_ne_top)
  have htopQ : ∀ᵐ Z ∂(volume : Measure (Config N)), Q Z ≠ ⊤ :=
    ae_of_all _ (fun _ => ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top)
  haveI : SigmaFinite (volume : Measure (Config N)) := sigmaFinite_volume_config N
  rw [hF, hQ, measureAffinity_withDensity volume hmeasF hmeasQ htopF htopQ]
  apply lintegral_congr_ae
  filter_upwards [Measure.rnDeriv_withDensity volume hmeasF,
    Measure.rnDeriv_withDensity volume hmeasQ] with Z hZf hZq
  rw [hZf, hZq]

end RieszChaos.ProofsB
