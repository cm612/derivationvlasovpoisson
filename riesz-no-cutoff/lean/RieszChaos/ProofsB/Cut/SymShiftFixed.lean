module
public import RieszChaos.ProofsB.Cut.SymShiftEval

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Filter MeasureTheory Set
open scoped ENNReal Topology Interval InnerProductSpace

def cut_sym_fixed (D : CutTrial) (R : ℕ → ℝ) : Prop :=
  ∀ N : ℕ, ∀ r h s : ℝ, 0 < r → 0 < h → h ≤ 1 → s ∈ Icc 0 D.T →
    let p := cut_sym_p D R N r h s
    let g := midPrimitiveG p
    let μ := vlasovMeasure D.g s
    (∀ x : Pos, ∀ j : Phase, Differentiable ℝ (fun v : Pos => p (x,v) j)) ∧
    Measurable (Function.uncurry p) ∧ Measurable (Function.uncurry g) ∧
    IsSeparatelyCentred μ p ∧
    (∃ C ≥ 0, (∀ i j, |p i j| ≤ C) ∧ ∀ i j, ‖g i j‖ ≤ C) ∧
    (∀ i, (∫ j, g i j ∂μ) = 0) ∧
    (∀ i, (∫ j, micTriDrift D.T h (cut_sym_Q D R N r) D.flow.Φ s i j ∂μ) = 0)

end RieszChaos.ProofsB
