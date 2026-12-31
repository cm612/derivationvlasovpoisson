module

public import RieszChaos.ProofsB.Cut.DiscardScore
public import RieszChaos.ProofsB.Cut.SourceScore

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory

def cut_discard_nonordinary : Prop := ∀ D : CutTrial, ¬ cut_is_score D → cut_discard_at D

def cut_source_nonordinary : Prop := ∀ D : CutTrial, ¬ cut_is_score D →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T,
      let Q := pairKernelAverage (N := N) (cut_Q D N s)
      MemLp Q 2 (productLaw (D.F N) s N) ∧
      eLpNorm Q 2 (productLaw (D.F N) s N) ≤ ENNReal.ofReal (C * (N : ℝ)^((49:ℝ)/100))

/-- The remaining discard estimate concerns the polynomial-symbol and
mixture trials outside the ordinary score case. -/
theorem cut_discard_cases : cut_E8b ↔ cut_discard_nonordinary := by
  constructor
  · intro h D _
    exact h D
  · intro h D
    by_cases hD : cut_is_score D
    · exact cut_discard_score D hD
    · exact h D hD

/-- The remaining source estimate concerns the polynomial-symbol and
mixture trials outside the ordinary score case. -/
theorem cut_source_cases : cut_E8source ↔ cut_source_nonordinary := by
  constructor
  · intro h D _
    exact h D
  · intro h D
    by_cases hD : cut_is_score D
    · exact cut_source_score D hD
    · exact h D hD

end RieszChaos.ProofsB
