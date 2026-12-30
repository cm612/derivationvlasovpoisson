module

public import RieszChaos.ProofsB.VarSup.FractionCLT
public import RieszChaos.ProofsB.VarSup.FractionTransport

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory Topology

namespace RieszChaos.ProofsB

/-- Along any diverging sequence of sample sizes, expectations of bounded continuous
tests of the normalized full sample sum converge to the Gaussian expectation. -/
theorem varSup_fraction_full {d : ℕ} {μ : Measure Phase} [IsProbabilityMeasure μ]
    (a : Phase → EuclideanSpace ℝ (Fin d)) (ha : Measurable a) (ha2 : MemLp a 2 μ)
    (hz : (∫ z, a z ∂μ) = 0)
    (S : Matrix (Fin d) (Fin d) ℝ) (hc : ∀ i j, cov[(a · i), (a · j); μ] = S i j)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (H : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ) :
    Tendsto (fun n => ∫ z : Config (N n), H ((Real.sqrt (N n))⁻¹ • ∑ i, a (z i))
        ∂productMeasure μ (N n))
      atTop (𝓝 (∫ z, H z ∂multivariateGaussian 0 S)) := by
  have : ∀ n, IsProbabilityMeasure (productMeasure μ n) := fun n =>
    inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n => μ)))
  have h := varSup_fraction_clt a ha ha2 hz S hc
  have htest := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    h.forall_aemeasurable h.aemeasurable_limit).mp h H
  simpa only [Function.comp_def, id_eq] using htest.comp hN

/-- At arbitrary times in the profile interval, backward transport reduces the
full sample expectation to the same initial-law Gaussian limit. -/
theorem varSup_fraction_full_pullback {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (D : LinearisedData α T f)
    (t : ℕ → ℝ) (ht : ∀ n, t n ∈ processTimeInterval T) {d : ℕ}
    (a : Phase → EuclideanSpace ℝ (Fin d)) (ha : Measurable a)
    (ha2 : MemLp a 2 (vlasovMeasure f 0)) (hz : (∫ z, a z ∂vlasovMeasure f 0) = 0)
    (S : Matrix (Fin d) (Fin d) ℝ)
    (hc : ∀ i j, cov[(a · i), (a · j); vlasovMeasure f 0] = S i j)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (H : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ) :
    Tendsto (fun n => ∫ z : Config (N n),
        H ((Real.sqrt (N n))⁻¹ • ∑ i, a (backwardCharacteristic D.Φ (t n) (z i)))
          ∂productLaw f (t n) (N n))
      atTop (𝓝 (∫ z, H z ∂multivariateGaussian 0 S)) := by
  have : IsProbabilityMeasure (vlasovMeasure f 0) := isProbabilityMeasure_vlasovMeasure_zero hf
  have htest := varSup_fraction_full a ha ha2 hz S hc hN H
  apply htest.congr'
  apply Eventually.of_forall
  intro n
  let U : Config (N n) → EuclideanSpace ℝ (Fin d) :=
    fun z => (Real.sqrt (N n))⁻¹ • ∑ i, a (z i)
  let W : Config (N n) → Config (N n) :=
    fun z i => backwardCharacteristic D.Φ (t n) (z i)
  have hU : Measurable U := by
    dsimp [U]
    fun_prop
  have hW : MeasurePreserving W (productLaw f (t n) (N n)) (initialProductLaw (f 0) (N n)) :=
    varSup_fraction_transport hf D (ht n) (N n)
  change (∫ z, H (U z) ∂initialProductLaw (f 0) (N n)) =
    ∫ z, H (U (W z)) ∂productLaw f (t n) (N n)
  rw [← hW.map_eq, integral_map hW.measurable.aemeasurable]
  exact (H.continuous.measurable.comp hU).aestronglyMeasurable

end RieszChaos.ProofsB
