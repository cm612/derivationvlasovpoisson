module

public import RieszChaos.ProofsB.VarSup.ProjectionExcess
public import RieszChaos.ProofsB.VarSup.ProjectionPair
public import RieszChaos.ProofsB.VarSup.ProjectionRatio
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Projection of a bounded likelihood test onto an observation (TeX 713–727) -/

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set

variable {Ω Z E : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- The TV error is bounded by the full overlap error. -/
theorem varSup_projection_bound {μ : Measure Ω} [IsProbabilityMeasure μ] (L : Ω → ℝ)
    (hL : AEMeasurable L μ) (hn : ∀ z, 0 ≤ L z)
    (G : Measure Ω) [IsProbabilityMeasure G]
    (hG : G = μ.withDensity (fun z => ENNReal.ofReal (L z)))
    {ν : Measure Z} [IsProbabilityMeasure ν]
    {η : Measure E} [IsProbabilityMeasure η]
    (O : Ω → Z) (hO : Measurable O) (V : Ω → E) (hV : Measurable V)
    (a : Z → E) (ha : Measurable a) (X : Ω → E) (hX : Measurable X)
    (hx : ∀ᵐ z ∂G, X z = a (O z) + V z)
    (hpair : G.map (fun z => (O z,V z)) = ν.prod η)
    (H : BoundedContinuousFunction E ℝ) :
    |tvDistPaper (μ.map O) ν -
      ∫ u, max ((∫ v, H (u+v) ∂η) - 1) 0 ∂ν.map a| ≤
        1 + (∫ z, H (X z) ∂G) - 2 * ∫ z, min 1 (L z * H (X z)) ∂μ := by
  let d (u : E) := ∫ v, H (u+v) ∂η
  have hc : Continuous d :=
    (varSup_projection_inner H).comp (continuous_id.prodMk (continuous_const (y := η.toProbabilityMeasure)))
  have hi : Integrable (d ∘ a) ν := by
    refine (integrable_const ‖H‖).mono' (hc.measurable.comp ha).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun z => ?_
    exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun _ =>
      H.norm_coe_le_norm _) |>.trans (by simp)
  have hP : IsProbabilityMeasure (μ.map O) := ⟨by rw [Measure.map_apply hO MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hm : Continuous (fun u => max ((∫ v, H (u+v) ∂η) - 1) 0) :=
    (hc.sub continuous_const).max continuous_const
  rw [integral_map ha.aemeasurable hm.aestronglyMeasurable]
  refine varSup_projection_excess _ _ (d ∘ a) (hc.measurable.comp ha) hi _ ?_
  intro A hA
  have he := varSup_projection_pair O hO V hV a ha X hx hpair H hA
  have hint : Integrable (fun z => H (X z)) G :=
    (integrable_const ‖H‖).mono' (H.continuous.measurable.comp hX).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => H.norm_coe_le_norm _)
  rw [Measure.real, Measure.map_apply hO hA]
  change |μ.real (O ⁻¹' A) - ∫ z in A, d (a z) ∂ν| ≤ _
  rw [← show (∫ z in O ⁻¹' A, H (X z) ∂G) = ∫ z in A, d (a z) ∂ν from he]
  rw [hG] at hint ⊢
  exact varSup_projection_ratio L hL hn _ hint _ (hO hA)

end RieszChaos.ProofsB
