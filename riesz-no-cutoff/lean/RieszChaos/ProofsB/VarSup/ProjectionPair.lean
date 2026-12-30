module

public import RieszChaos.ProofsB.VarSup.ProjectionContinuous
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Projection of a bounded likelihood test onto an observation (TeX 713–727) -/

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set

variable {Ω Z E : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- The reference law splits into the observed data and an independent
noise term. Its bounded cylindrical reweighting can therefore be
integrated over the unobserved component. -/
theorem varSup_projection_pair {μ : Measure Ω} {ν : Measure Z} [IsProbabilityMeasure ν]
    {η : Measure E} [IsProbabilityMeasure η]
    (O : Ω → Z) (hO : Measurable O) (V : Ω → E) (hV : Measurable V)
    (a : Z → E) (ha : Measurable a) (X : Ω → E)
    (hx : ∀ᵐ z ∂μ, X z = a (O z) + V z)
    (hpair : μ.map (fun z => (O z,V z)) = ν.prod η)
    (H : BoundedContinuousFunction E ℝ) {A : Set Z} (hA : MeasurableSet A) :
    (∫ z in O ⁻¹' A, H (X z) ∂μ) = ∫ y in A, (∫ v, H (a y + v) ∂η) ∂ν := by
  let e : Ω → Z × E := fun z => (O z,V z)
  let F : Z × E → ℝ := fun w => H (a w.1 + w.2)
  have he : Measurable e := hO.prodMk hV
  have hF : Measurable F := H.continuous.measurable.comp ((ha.comp measurable_fst).add measurable_snd)
  have hi : Integrable F (ν.prod η) :=
    (integrable_const ‖H‖).mono' hF.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => H.norm_coe_le_norm _)
  let B : Set (Z × E) := Prod.fst ⁻¹' A
  have hB : MeasurableSet B := measurable_fst hA
  calc
    _ = ∫ z in O ⁻¹' A, F (e z) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hx] with z hz
      exact congrArg H hz
    _ = ∫ z, B.indicator F (e z) ∂μ := by
      rw [← integral_indicator (hO hA)]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z => by
        by_cases hz : O z ∈ A
        · exact (indicator_of_mem (show z ∈ O ⁻¹' A from hz) _).trans
            (indicator_of_mem (show e z ∈ B from hz) _).symm
        · exact (indicator_of_notMem (show z ∉ O ⁻¹' A from hz) _).trans
            (indicator_of_notMem (show e z ∉ B from hz) _).symm
    _ = ∫ w, B.indicator F w ∂ν.prod η := by
      rw [← integral_map he.aemeasurable (hF.indicator hB).aestronglyMeasurable]
      exact congrArg (fun ρ => ∫ w, B.indicator F w ∂ρ) hpair
    _ = _ := by
      rw [integral_prod _ (hi.indicator hB), ← integral_indicator hA]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by
        by_cases hy : y ∈ A
        · simp only [B, Set.indicator, mem_preimage, hy, ite_true]
          rfl
        · simp [B, Set.indicator, hy]

end RieszChaos.ProofsB
