module

public import RieszChaos.ProofsB.Cut.SourcePolynomial

@[expose] public section
namespace RieszChaos.ProofsB

open Filter MeasureTheory Set

def cut_source_mixture : Prop := ∀ D : CutTrial,
  CutMixture D.α D.T D.g D.flow.Φ D.F → (∀ N, D.a N = velocityScore (D.F N)) →
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T,
    let Q := pairKernelAverage (N := N) (cut_Q D N s)
    MemLp Q 2 (productLaw (D.F N) s N) ∧
    eLpNorm Q 2 (productLaw (D.F N) s N) ≤ ENNReal.ofReal (C * (N : ℝ)^((49:ℝ)/100))

/-- Ordinary and polynomial scores discharge both fixed-law cases of
the initial source estimate. -/
theorem cut_source_mixture_cases : cut_E8source ↔ cut_source_mixture := by
  constructor
  · intro h D _ _
    exact h D
  · intro h D
    rcases D.regime with ⟨hF,hb,hscore | hpoly⟩ | ⟨hm,ha⟩
    · exact cut_source_score D ⟨hscore.1,hF,hscore.2⟩
    · obtain ⟨_, _, b, hbpoly, haeq⟩ := hpoly
      exact cut_source_polynomial D hb hF hbpoly haeq
    · exact h D hm ha

end RieszChaos.ProofsB
