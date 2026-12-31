module

public import RieszChaos.ProofsB.Cut.CutMicroRows
public import RieszChaos.ProofsB.Cut.MixBracket

/-! # The cost of centring with the profile instead of the mixture -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory

/-- The one-body terms of the two centrings differ by the weight `N⁻²` of the envelope times a
polynomial in the brackets, and there are `N` of them. -/
theorem psj_centre (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    {a : ℝ → Phase → Pos} (ha : UniformPolynomialSymbolBounds D.T a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval D.T,
      let L := fun Z : Config N =>
        pairKernelAverage (separatelyCentredKernel (vlasovMeasure D.g t) (symbolKernel 2 a t)) Z -
        pairKernelAverage (separatelyCentredKernel (vlasovMeasure (D.F N) t)
          (symbolKernel 2 a t)) Z
      Integrable L (productLaw D.g t N) ∧ configL1Norm D.g t L ≤ C := by
  sorry

end RieszChaos.ProofsB
