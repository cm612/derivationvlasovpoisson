module
public import VPFPChaos.Tracking.L.DensityDomination
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Block L: density bounds for mixtures of bounded-density measures

If a measurable map `G : Pos × Ω → Pos` has, for almost every `ω`, a push-forward of the
finite measure `σ` under `z ↦ G (z, ω)` which is dominated by `C` times Lebesgue measure,
then the push-forward of the product `σ.prod ν` under `G` (with `ν` a probability measure)
has a density bounded by `C`.  This is the measure-theoretic mixture step used to pass
fixed-noise spatial density bounds to the law of the reference position.
-/

@[expose] public section

namespace VPFPChaos.Tracking

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

/-- **Mixture of bounded-density measures.** -/
theorem trkL_densityBoundedBy_prod_map_mixture
    {Ω : Type*} [MeasurableSpace Ω]
    {σ : Measure Pos} [IsFiniteMeasure σ] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {G : Pos × Ω → Pos} (hGmeas : Measurable G)
    (hGsec : ∀ ω, Measurable fun z : Pos => G (z, ω))
    {C : ℝ} (hC : 0 ≤ C)
    (hfiber : ∀ᵐ ω ∂ν,
      σ.map (fun z : Pos => G (z, ω)) ≤
        volume.withDensity (fun _ : Pos => ENNReal.ofReal C)) :
    trkL_densityBoundedBy C ((σ.prod ν).map G) := by
  haveI : IsFiniteMeasure (σ.prod ν) := inferInstance
  haveI : IsFiniteMeasure ((σ.prod ν).map G) := Measure.isFiniteMeasure_map (σ.prod ν) G
  have hle : (σ.prod ν).map G ≤ volume.withDensity (fun _ : Pos => ENNReal.ofReal C) := by
    rw [Measure.le_iff]
    intro A hA
    rw [Measure.map_apply hGmeas hA]
    calc (σ.prod ν) (G ⁻¹' A)
        = ∫⁻ ω, σ ((fun z : Pos => (z, ω)) ⁻¹' (G ⁻¹' A)) ∂ν :=
          Measure.prod_apply_symm (hGmeas hA)
      _ = ∫⁻ ω, σ.map (fun z : Pos => G (z, ω)) A ∂ν := by
          apply lintegral_congr
          intro ω
          rw [Measure.map_apply (hGsec ω) hA]
          rfl
      _ ≤ ∫⁻ _ω, ENNReal.ofReal C * (volume : Measure Pos) A ∂ν := by
          refine lintegral_mono_ae ?_
          filter_upwards [hfiber] with ω hω
          have hω' := hω A
          rw [MeasureTheory.withDensity_apply _ hA, setLIntegral_const] at hω'
          exact hω'
      _ = ENNReal.ofReal C * (volume : Measure Pos) A := by
          rw [lintegral_const, measure_univ, mul_one]
        _ = volume.withDensity (fun _ : Pos => ENNReal.ofReal C) A := by
          rw [MeasureTheory.withDensity_apply _ hA, setLIntegral_const]
  exact trkL_densityBoundedBy_of_le_smul hC hle

end VPFPChaos.Tracking
