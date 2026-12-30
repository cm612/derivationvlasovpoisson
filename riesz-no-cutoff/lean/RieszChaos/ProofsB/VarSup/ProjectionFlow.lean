module

public import RieszChaos.ProofsB.VarSup.LikelihoodLaw
public import RieszChaos.Main.FieldPath

@[expose] public section

open MeasureTheory Set

namespace RieszChaos.ProofsB

/-- The path log-likelihood depends measurably on the initial configuration. -/
theorem varSup_projection_log {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow α S) {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    Measurable (pathLogRatio S f (f 0) s) := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hf.hT]⟩
  have hm₀ := (hf.schwartz.contDiff 0 h0).continuous.measurable
  have hmₛ := (hf.schwartz.contDiff s hs).continuous.measurable
  refine Finset.measurable_sum _ fun i _ => ?_
  exact (Real.measurable_log.comp (hm₀.comp (measurable_pi_apply i))).sub
    (Real.measurable_log.comp (hmₛ.comp ((measurable_pi_apply i).comp (hS.measurable s))))

/-- Applying the flow to the reweighted initial configurations and projecting
gives the marginal for independent sampling at the weighting time. -/
theorem varSup_projection_flow_map {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow α S) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    (t : ℝ) (k : ℕ) (hk : k ≤ N) :
    let F := (initialProductLaw (f 0) N).withDensity
      (fun z => ENNReal.ofReal (Real.exp (-pathLogRatio S f (f 0) s z)))
    F.map (fun z i => S t z (Fin.castLE hk i)) = marginalLaw S (f s) (t - s) k hk := by
  intro F
  let p (z : Config N) (i : Fin k) := z (Fin.castLE hk i)
  have hp : Measurable p := measurable_pi_iff.mpr fun i => measurable_pi_apply (Fin.castLE hk i)
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hf.hT]⟩
  have hfin := (hf.schwartz.contDiff 0 h0).continuous.measurable
  have hfree₀ : ∀ᵐ z ∂initialProductLaw (f 0) N, IsCollisionFree z := by
    rw [ae_iff]
    refine measure_mono_null ?_ (initialProductLaw_collisionSet_eq_zero hfin)
    intro z hz
    by_contra hn
    exact hz ((isCollisionFree_iff_not_mem_collisionSet z).mpr hn)
  have hfree : ∀ᵐ z ∂F, IsCollisionFree z :=
    (withDensity_absolutelyContinuous _ _).ae_le hfree₀
  have hcompose : (S (t-s) ∘ S s) =ᵐ[F] S t := by
    filter_upwards [hfree] with z hz
    simpa only [Function.comp_apply, sub_add_cancel] using (hS.flow_add (t-s) s z hz).symm
  have hmap : F.map (S s) = productLaw f s N := varSup_likelihood_law hf hS hs
  have hflow : F.map (S t) = (productLaw f s N).map (S (t - s)) := by
    rw [← hmap, Measure.map_map (hS.measurable _) (hS.measurable _)]
    exact Measure.map_congr hcompose.symm
  change F.map (p ∘ S t) = ((productLaw f s N).map (S (t - s))).map p
  rw [← Measure.map_map hp (hS.measurable t), hflow]

/-- The reweighted initial law is a probability measure and its projected
flow has the shifted marginal law. -/
theorem varSup_projection_flow {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (D : LinearisedData α T f) {N : ℕ}
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) (t : ℝ) (k : ℕ) (hk : k ≤ N) :
    let F := (initialProductLaw (f 0) N).withDensity
      (fun z => ENNReal.ofReal (Real.exp (-pathLogRatio S f (f 0) s z)))
    IsProbabilityMeasure F ∧
      F.map (fun z i => S t z (Fin.castLE hk i)) = marginalLaw S (f s) (t - s) k hk := by
  intro F
  refine ⟨?_, varSup_projection_flow_map hf hS hs t k hk⟩
  let _ : IsProbabilityMeasure (productLaw f s N) :=
    isProbabilityMeasure_productLaw (hf.isProbabilityMeasure_vlasovMeasure D.frame hs)
  constructor
  have h := congrArg (fun M : Measure (Config N) => M univ) (varSup_likelihood_law hf hS hs)
  change (F.map (S s)) univ = productLaw f s N univ at h
  rwa [Measure.map_apply (hS.measurable s) MeasurableSet.univ, preimage_univ,
    (measure_univ : productLaw f s N univ = 1)] at h

end RieszChaos.ProofsB
