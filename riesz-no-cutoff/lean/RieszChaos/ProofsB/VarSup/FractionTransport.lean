module

public import RieszChaos.Main.ProcessData

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace RieszChaos.ProofsB

/-- The backward characteristic takes a product of time-t samples to the initial
product law, coordinate by coordinate. -/
theorem varSup_fraction_transport {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (D : LinearisedData α T f)
    {t : ℝ} (ht : t ∈ processTimeInterval T) (k : ℕ) :
    MeasurePreserving (fun z : Config k => fun i => backwardCharacteristic D.Φ t (z i))
      (productLaw f t k) (initialProductLaw (f 0) k) := by
  have : IsProbabilityMeasure (vlasovMeasure f 0) := isProbabilityMeasure_vlasovMeasure_zero hf
  exact measurePreserving_pi (fun _ : Fin k => vlasovMeasure f t)
    (fun _ : Fin k => vlasovMeasure f 0) fun _ =>
      D.frame.pushes_measure_backward t (mem_profileTimeInterval_of_mem_processTimeInterval ht)

/-- A normalized sum of backward-transported observations at time t has its
initial product law for any normalization size. -/
theorem varSup_fraction_pullback {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (D : LinearisedData α T f)
    {t : ℝ} (ht : t ∈ processTimeInterval T) (k : ℕ)
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [BorelSpace E] [SecondCountableTopology E]
    (N : ℕ) (a : Phase → E) (ha : Measurable a) :
    (productLaw f t k).map
        (fun z => (Real.sqrt N)⁻¹ • ∑ i, a (backwardCharacteristic D.Φ t (z i))) =
      (initialProductLaw (f 0) k).map (fun z => (Real.sqrt N)⁻¹ • ∑ i, a (z i)) := by
  let W : Config k → Config k := fun z i => backwardCharacteristic D.Φ t (z i)
  let U : Config k → E := fun z => (Real.sqrt N)⁻¹ • ∑ i, a (z i)
  have hW : MeasurePreserving W (productLaw f t k) (initialProductLaw (f 0) k) :=
    varSup_fraction_transport hf D ht k
  have hU : Measurable U := by
    dsimp [U]
    fun_prop
  change (productLaw f t k).map (U ∘ W) = (initialProductLaw (f 0) k).map U
  rw [← Measure.map_map hU hW.measurable, hW.map_eq]

end RieszChaos.ProofsB
