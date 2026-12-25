module

public import RieszChaos.ProofsB.VariantSub.PosteriorFlow

/-! # Joint affinity measurability at a fixed time, for any variant flow -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory
open scoped ENNReal

theorem variant_affinity_measurable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {S : ℝ→Config N→Config N} (hS : VariantPosteriorFlow S)
    (t : ℝ) {f q : Ω→Phase→ℝ}
    (hf : Measurable (Function.uncurry f)) (hq : Measurable (Function.uncurry q))
    (hn : ∀ ω z,0≤f ω z) :
    Measurable (fun ω=>ENNReal.ofReal (rnAffinityReal volume (particleLaw S (f ω) t)
      (initialProductLaw (q ω) N))) := by
  let F (p : Ω×Config N) :=
    ENNReal.ofReal (jointDensity (collisionFreeFlowModification S) (f p.1) t p.2)
  let Q (p : Ω×Config N) := ∏ j,ENNReal.ofReal (q p.1 (p.2 j))
  let lam := (volume : Measure (Config N))
  letI : SigmaFinite lam := sigmaFinite_volume_config N
  have hflow : Measurable (fun p : Ω×Config N=>collisionFreeFlowModification S (-t) p.2) :=
    (measurable_collisionFreeFlowModification S _ (hS.measurable _)).comp measurable_snd
  have hF : Measurable F := by
    unfold F jointDensity
    exact (Finset.measurable_prod _ fun j _=>hf.comp (measurable_fst.prodMk
      ((measurable_pi_apply j).comp hflow))).ennreal_ofReal
  have hQ : Measurable Q := Finset.measurable_prod _ fun j _=>
    (hq.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))).ennreal_ofReal
  let B (p : Ω×Config N) := ENNReal.ofReal (Real.sqrt ((F p).toReal*(Q p).toReal))
  have hB : Measurable B :=
    (Real.continuous_sqrt.measurable.comp (hF.ennreal_toReal.mul hQ.ennreal_toReal)).ennreal_ofReal
  have he : (fun ω=>rnAffinityReal lam (particleLaw S (f ω) t) (initialProductLaw (q ω) N)) =
      fun ω=>(∫⁻ z,B (ω,z) ∂lam).toReal := by
    funext ω
    have hFω : Measurable (fun z=>F (ω,z)) := hF.comp (measurable_const.prodMk measurable_id)
    have hQω : Measurable (fun z=>Q (ω,z)) := hQ.comp (measurable_const.prodMk measurable_id)
    have hP : particleLaw S (f ω) t=lam.withDensity (fun z=>F (ω,z)) := hS.density hf.of_uncurry_left (hn ω) t
    have hq' : initialProductLaw (q ω) N=lam.withDensity (fun z=>Q (ω,z)) :=
      productMeasure_eq_withDensity hq.of_uncurry_left
    rw [hP,hq']
    unfold rnAffinityReal rnAffinity
    congr 1
    apply lintegral_congr_ae
    filter_upwards [Measure.rnDeriv_withDensity lam hFω,Measure.rnDeriv_withDensity lam hQω]
      with z hfz hqz
    rw [hfz,hqz]
  change Measurable (ENNReal.ofReal ∘ (fun ω=>rnAffinityReal lam (particleLaw S (f ω) t) (initialProductLaw (q ω) N)))
  rw [he]
  exact hB.lintegral_prod_right'.ennreal_toReal.ennreal_ofReal

end RieszChaos.ProofsB
