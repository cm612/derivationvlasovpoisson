module

public import RieszChaos.ProofsB.Cut.TriMarked

@[expose] public section

open Set Filter
open scoped ContDiff

namespace RieszChaos.ProofsB

/-- The symbol jets along either tested endpoint on the good mark set. -/
def SgeSymbolTarget (D : CutTrial) (J : ℕ) (κ : ℝ) : Prop :=
    (∀ N, 1 ≤ N → ∀ t ∈ profileTimeInterval D.T, ContDiff ℝ ∞ (D.a N t)) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ d ≤ δ, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
      ∀ (i j k : Fin N) (Z : Config N), i ≠ j → (k = i ∨ k = j) →
      Z ∈ cut_tri_good_marks D s N d → ∀ u ∈ Icc 0 (signH D.row N), ∀ m ≤ J,
      ‖iteratedFDeriv ℝ m (D.a N (flowClamp D.T (s+u)))
        (predictedPath D.α D.χ D.row D.flow.Φ n s N i j k u Z)‖ ≤ C * (N : ℝ)^κ

end RieszChaos.ProofsB
