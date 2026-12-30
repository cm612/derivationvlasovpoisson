module

public import RieszChaos.ProofsB.VarSup.LikelihoodLaw
public import RieszChaos.ProofsB.VarSup.LikelihoodIneq
public import RieszChaos.Proofs.VlasovFrame

@[expose] public section

open MeasureTheory Set

namespace RieszChaos.ProofsB

/-- The two particle-law comparisons follow by applying the likelihood bounds
to the event pulled back along the flow. -/
theorem varSup_likelihood_particle {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (ha : IsRieszExponent α) {N : ℕ}
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) {A : Set (Config N)} (hA : MeasurableSet A)
    {K : ℝ} (hK : 0 < K) :
    let μ := initialProductLaw (f 0) N
    let u := pathLogRatio S f (f 0) t
    let p := (particleLaw S (f 0) t).real A
    let q := (productLaw f t N).real A
    q ≤ K*p + (1 - ∫ z, min (Real.exp (-u z)) K ∂μ) ∧
      p ≤ K*q + (1 - ∫ z, min (K * Real.exp (-u z)) 1 ∂μ) := by
  intro μ u p q
  let ν := μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-u z)))
  obtain ⟨Φ, hΦ⟩ := Proofs.exists_vlasovFrame_proof hf.toC2 ha
  let _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_initialProductLaw (isProbabilityMeasure_vlasovMeasure_zero hf)
  let _ : IsProbabilityMeasure (productLaw f t N) :=
    isProbabilityMeasure_productLaw (hf.isProbabilityMeasure_vlasovMeasure hΦ ht)
  have hmap : ν.map (S t) = productLaw f t N := varSup_likelihood_law hf hS ht
  have hprob : IsProbabilityMeasure ν := by
    constructor
    have h := congrArg (fun M : Measure (Config N) => M univ) hmap
    rwa [Measure.map_apply (hS.measurable t) MeasurableSet.univ, preimage_univ,
      (measure_univ : productLaw f t N univ = 1)] at h
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hf.hT]⟩
  have hmf₀ := (hf.schwartz.contDiff 0 h0).continuous.measurable
  have hmft := (hf.schwartz.contDiff t ht).continuous.measurable
  have hu : Measurable u := by
    refine Finset.measurable_sum _ (fun i _ => ?_)
    have hi : Measurable (fun Z => S t Z i) :=
      (measurable_pi_apply i).comp (hS.measurable t)
    exact (Real.measurable_log.comp (hmf₀.comp (measurable_pi_apply i))).sub
      (Real.measurable_log.comp (hmft.comp hi))
  let B := S t ⁻¹' A
  have hB : MeasurableSet B := hS.measurable t hA
  have hp : μ.real B = p :=
    (map_measureReal_apply_of_aemeasurable (hS.measurable t).aemeasurable hA).symm
  have hq : ν.real B = q := by
    rw [← map_measureReal_apply_of_aemeasurable (hS.measurable t).aemeasurable hA, hmap]
  have h := varSup_likelihood_ineq hu.aemeasurable hprob hB hK
  change ν.real B ≤ K*μ.real B + (1 - ∫ z, min (Real.exp (-u z)) K ∂μ) ∧
    μ.real B ≤ K*ν.real B + (1 - ∫ z, min (K * Real.exp (-u z)) 1 ∂μ) at h
  rwa [hp, hq] at h

end RieszChaos.ProofsB
