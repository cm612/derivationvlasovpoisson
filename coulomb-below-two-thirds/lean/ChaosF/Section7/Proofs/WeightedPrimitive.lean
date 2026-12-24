module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace ChaosF.S7

open MeasureTheory

/-- A weighted primitive with a jointly continuous integrand and a variable
right endpoint. The affine time weight is handled by two unweighted primitives. -/
theorem continuous_weighted_primitive {X E : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [LocallyCompactSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    {f : X → ℝ → E} (hf : Continuous f.uncurry) (a : ℝ) :
    Continuous (fun p : X × ℝ => ∫ u in a..p.2, (p.2-u) • f p.1 u) := by
  let g (x : X) (u : ℝ) := u • f x u
  have hg : Continuous g.uncurry := (continuous_snd : Continuous (Prod.snd : X × ℝ → ℝ)).smul hf
  have h₁ : Continuous (fun p : X × ℝ => ∫ u in a..p.2, f p.1 u) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous (μ := volume) (a₀ := a) hf
  have h₂ : Continuous (fun p : X × ℝ => ∫ u in a..p.2, g p.1 u) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous (μ := volume) (a₀ := a) hg
  refine ((continuous_snd.smul h₁).sub h₂).congr ?_
  intro p
  have h₀ : Continuous (f p.1) := hf.comp (continuous_const.prodMk continuous_id)
  have h₁' : Continuous (g p.1) := hg.comp (continuous_const.prodMk continuous_id)
  symm
  change (∫ u in a..p.2, (p.2-u) • f p.1 u) =
    p.2 • (∫ u in a..p.2, f p.1 u) - ∫ u in a..p.2, g p.1 u
  simp_rw [sub_smul]
  change (∫ u in a..p.2, p.2 • f p.1 u - g p.1 u) = _
  have h₀' : IntervalIntegrable (fun u => p.2 • f p.1 u) volume a p.2 :=
    ((continuous_const (y := p.2)).smul h₀).intervalIntegrable _ _
  have h₂' : IntervalIntegrable (g p.1) volume a p.2 := h₁'.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub h₀' h₂',intervalIntegral.integral_smul]

end ChaosF.S7
