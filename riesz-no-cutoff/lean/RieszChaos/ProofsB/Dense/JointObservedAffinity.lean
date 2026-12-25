module

public import RieszChaos.ProofsB.Dense.JointNewton

/-! # Joint measurability of the actual observed particle-law affinity -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory
open scoped ENNReal

/-- Integrating the inverse-flow density over the unobserved labels gives
a jointly measurable marginal density. This works with arbitrary
measurable time and profile parameters, and with the original-N reference. -/
theorem dense_joint_observed_affinity {Ω : Type*} [MeasurableSpace Ω] {α : ℝ} {N k : ℕ}
    (hk : k≤N) {S : ℝ→Config N→Config N} (hS : IsRieszParticleFlow α S)
    {t : Ω→ℝ} (ht : Measurable t) {f q : Ω→Phase→ℝ}
    (hf : Measurable (Function.uncurry f)) (hq : Measurable (Function.uncurry q))
    (hpos : ∀ ω z,0≤f ω z) :
    Measurable (fun ω=>rnAffinityReal volume (marginalLaw S (f ω) (t ω) k hk)
      (initialProductLaw (q ω) k)) := by
  let F (p : Ω×Config N) :=
    ENNReal.ofReal (jointDensity (collisionFreeFlowModification S) (f p.1) (t p.1) p.2)
  let G (p : Ω×Config k) := ∫⁻ y : Config (N-k), F (p.1,(configSplitEquiv hk).symm (p.2,y))
  let Q (p : Ω×Config k) := ∏ j, ENNReal.ofReal (q p.1 (p.2 j))
  let lam := (volume : Measure (Config k))
  letI : SigmaFinite lam := sigmaFinite_volume_config k
  letI : SigmaFinite (volume : Measure (Config (N-k))) := sigmaFinite_volume_config (N-k)
  have hflow : Measurable (fun p : Ω×Config N=>collisionFreeFlowModification S (-t p.1) p.2) :=
    (dense_collision_free_flow_joint hS).comp ((ht.comp measurable_fst).neg.prodMk measurable_snd)
  have hF : Measurable F := by
    unfold F jointDensity
    exact (Finset.measurable_prod _ fun j _=>hf.comp (measurable_fst.prodMk
      ((measurable_pi_apply j).comp hflow))).ennreal_ofReal
  have hG : Measurable G := by
    have H : Measurable (fun p : (Ω×Config k)×Config (N-k) =>
        F (p.1.1,(configSplitEquiv hk).symm (p.1.2,p.2))) :=
      hF.comp ((measurable_fst.comp measurable_fst).prodMk
        ((configSplitEquiv hk).symm.measurable.comp
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    exact H.lintegral_prod_right' 
  have hQ : Measurable Q := Finset.measurable_prod _ fun j _=>
    (hq.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))).ennreal_ofReal
  let B (p : Ω×Config k) := ENNReal.ofReal (Real.sqrt ((G p).toReal*(Q p).toReal))
  have hB : Measurable B :=
    (Real.continuous_sqrt.measurable.comp (hG.ennreal_toReal.mul hQ.ennreal_toReal)).ennreal_ofReal
  have he : (fun ω=>rnAffinityReal lam (marginalLaw S (f ω) (t ω) k hk)
    (initialProductLaw (q ω) k)) = fun ω => (∫⁻ z,B (ω,z) ∂lam).toReal := by
    funext ω
    have hFω : Measurable (fun z=>F (ω,z)) := hF.comp (measurable_const.prodMk measurable_id)
    have hGω : Measurable (fun z=>G (ω,z)) := hG.comp (measurable_const.prodMk measurable_id)
    have hQω : Measurable (fun z=>Q (ω,z)) := hQ.comp (measurable_const.prodMk measurable_id)
    have hP : marginalLaw S (f ω) (t ω) k hk = lam.withDensity (fun z=>G (ω,z)) := by
      unfold marginalLaw
      rw [posterior_particleLaw_eq_withDensity_jointDensity_of_flow hS hf.of_uncurry_left (hpos ω) (t ω)]
      exact firstKMarginal_volume_withDensity hk hFω
    have hq' : initialProductLaw (q ω) k = lam.withDensity (fun z=>Q (ω,z)) :=
      productMeasure_eq_withDensity hq.of_uncurry_left
    rw [hP,hq']
    unfold rnAffinityReal rnAffinity
    congr 1
    apply lintegral_congr_ae
    filter_upwards [Measure.rnDeriv_withDensity lam hGω,Measure.rnDeriv_withDensity lam hQω]
      with z hgz hqz
    rw [hgz,hqz]
  rw [he]
  exact hB.lintegral_prod_right'.ennreal_toReal

end RieszChaos.ProofsB
