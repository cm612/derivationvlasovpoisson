module

public import RieszChaos.ProofsB.VariantSub.LawDensity

/-! # The exact transport properties needed by the posterior calculation
Both singular and globally regular variant flows satisfy the same
measure-theoretic interface; no dynamics enter the posterior argument. -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

structure VariantPosteriorFlow {N : ℕ} (S : ℝ→Config N→Config N) : Prop where
  measurable : ∀ t,Measurable (S t)
  preserving : ∀ t,MeasurePreserving (S t) volume volume
  ae_inverse : ∀ t,∀ᵐ Z ∂(volume : Measure (Config N)),S (-t) (S t Z)=Z
  density : ∀ {fin : Phase→ℝ},Measurable fin → (∀ z,0≤fin z) → ∀ t,
    particleLaw S fin t=volume.withDensity
      (fun Z=>ENNReal.ofReal (jointDensity (collisionFreeFlowModification S) fin t Z))

private theorem variant_mod_agrees {N : ℕ} (S : ℝ→Config N→Config N) (t : ℝ) :
    collisionFreeFlowModification S t=ᵐ[volume] S t := by
  rw [Filter.EventuallyEq,ae_iff]
  refine measure_mono_null ?_ (volume_collisionSet_eq_zero N)
  intro Z hZ
  by_contra hnot
  exact hZ (collisionFreeFlowModification_agree S t hnot)

theorem VariantPosteriorFlow.ofVariant {N : ℕ} {α ρ : ℝ} {χ : ℝ→ℝ}
    {S : ℝ→Config N→Config N} (hS : IsVariantRieszParticleFlow α ρ χ S) :
    VariantPosteriorFlow S := by
  by_cases hρ : ρ=0
  · subst ρ
    have hs := isVariantRieszParticleFlow_zero_iff.mp hS
    refine ⟨hs.measurable,hs.volume_preserving_global,?_,posterior_particleLaw_eq_withDensity_jointDensity_of_flow hs⟩
    intro t
    have hfree : ∀ᵐ Z ∂(volume : Measure (Config N)),IsCollisionFree Z := by
      rw [ae_iff]; simpa [isCollisionFree_iff_not_mem_collisionSet] using volume_collisionSet_eq_zero N
    exact hfree.mono fun Z hZ=>hs.flow_neg_apply t hZ
  · have hs : IsRegularVariantFlow α ρ χ S := by simpa [IsVariantRieszParticleFlow,hρ] using hS
    have hinv (t : ℝ) (Z : Config N) : S (-t) (S t Z)=Z := by
      rw [←hs.flow_add,neg_add_cancel,hs.zero]
    refine ⟨hs.measurable,hs.volume_preserving,fun t=>ae_of_all _ (hinv t),?_⟩
    intro fin hm hfin t
    rw [particleLaw_eq_withDensity_jointDensity S hm hfin t (hinv t)
      (by simpa only [neg_neg] using hinv (-t)) (hs.measurable _) (hs.volume_preserving _)]
    apply withDensity_congr_ae
    filter_upwards [variant_mod_agrees S (-t)] with Z hZ
    simp only [jointDensity,hZ]

theorem variant_particleLaw_eq_modification {N : ℕ} (S : ℝ→Config N→Config N)
    {fin : Phase→ℝ} (hm : Measurable fin) (t : ℝ) :
    particleLaw S fin t=particleLaw (collisionFreeFlowModification S) fin t := by
  have habs : initialProductLaw fin N ≪ (volume : Measure (Config N)) := by
    rw [initialProductLaw,productMeasure_eq_withDensity hm]
    exact withDensity_absolutelyContinuous _ _
  exact Measure.map_congr (habs.ae_le (variant_mod_agrees S t).symm)

theorem VariantPosteriorFlow.modification {N : ℕ}
    {S : ℝ→Config N→Config N} (hS : VariantPosteriorFlow S) :
    VariantPosteriorFlow (collisionFreeFlowModification S) := by
  let U := collisionFreeFlowModification S
  have hU (t : ℝ) : Measurable (U t) := measurable_collisionFreeFlowModification S t (hS.measurable t)
  have he (t : ℝ) : U t=ᵐ[volume] S t := variant_mod_agrees S t
  have hMP (t : ℝ) : MeasurePreserving (U t) volume volume :=
    ⟨hU t,(Measure.map_congr (he t)).trans (hS.preserving t).map_eq⟩
  refine ⟨hU,hMP,?_,?_⟩
  · intro t
    filter_upwards [he t,(hMP t).quasiMeasurePreserving.ae (he (-t)),hS.ae_inverse t] with Z hZ hm hi
    change U (-t) (U t Z)=S (-t) (U t Z) at hm
    exact hm.trans ((congrArg (S (-t)) hZ).trans hi)
  · intro fin hm hh t
    have habs : initialProductLaw fin N ≪ (volume : Measure (Config N)) := by
      rw [initialProductLaw,productMeasure_eq_withDensity hm]
      exact withDensity_absolutelyContinuous _ _
    have hEq : particleLaw U fin t=particleLaw S fin t := Measure.map_congr (habs.ae_le (he t))
    rw [hEq,hS.density hm hh t]
    have hId : collisionFreeFlowModification U=U := by
      funext s Z
      by_cases hZ : Z∈collisionSet N
      · rw [collisionFreeFlowModification_of_mem U s hZ]
        exact (collisionFreeFlowModification_of_mem S s hZ).symm
      · exact collisionFreeFlowModification_agree U s hZ
    rw [hId]

end RieszChaos.ProofsB
