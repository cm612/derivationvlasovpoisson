module

public import RieszChaos.ProofsB.VarSup.ProjectionBound
public import RieszChaos.ProofsB.VarSup.ProjectionBridge

/-! # Two changes of measure on the same space (TeX 158–162, 698–727) -/

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory

variable {Ω Z E : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- The two endpoint densities share the same base measure. The
overlap integral can thus be tested at the two endpoints jointly. -/
theorem varSup_projection_two {μ : Measure Ω}
    (L R : Ω → ℝ) (hL : AEMeasurable L μ) (hR : AEMeasurable R μ)
    (hl : ∀ z, 0 < L z) (hr : ∀ z, 0 < R z)
    (F G : Measure Ω) [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (hF : F = μ.withDensity (fun z => ENNReal.ofReal (L z)))
    (hG : G = μ.withDensity (fun z => ENNReal.ofReal (R z)))
    {ν : Measure Z} [IsProbabilityMeasure ν]
    {η : Measure E} [IsProbabilityMeasure η]
    (O : Ω → Z) (hO : Measurable O) (V : Ω → E) (hV : Measurable V)
    (a : Z → E) (ha : Measurable a) (X : Ω → E) (hX : Measurable X)
    (hx : ∀ᵐ z ∂G, X z = a (O z) + V z)
    (hpair : G.map (fun z => (O z,V z)) = ν.prod η)
    (H : BoundedContinuousFunction E ℝ) :
    |tvDistPaper (F.map O) ν -
      ∫ u, max ((∫ v, H (u+v) ∂η) - 1) 0 ∂ν.map a| ≤
        1 + (∫ z, H (X z) ∂G) - 2 * ∫ z, min (L z) (R z * H (X z)) ∂μ := by
  have h := varSup_projection_bridge μ L R hL hR hl hr
  dsimp only at h
  rw [← hF, ← hG] at h
  have hb := varSup_projection_bound (fun z => R z / L z) h.1
    (fun z => div_nonneg (hr z).le (hl z).le) G h.2.1 O hO V hV a ha X hX hx hpair H
  rw [h.2.2 (fun z => H (X z))] at hb
  exact hb

end RieszChaos.ProofsB
