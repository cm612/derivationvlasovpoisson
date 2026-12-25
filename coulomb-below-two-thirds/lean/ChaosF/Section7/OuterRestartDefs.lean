module

public import ChaosF.Section7.SignedDefs

/-! # Part F, Section 7: the marker of an outer restart (definition used by `SignedNodes` and its proof files) -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical

namespace S7

open S6

/-- The marker of an outer restart. -/
def OutRestart (P : Prof) (F : Pred) {N : ℕ} (L : Restart N) (Λ : ℝ) : Prop := L.Ok F Λ ∧ L.Outer ∧ L.Em = outMark P N L.I.b ∧ L.T' = F.θ

end S7

end ChaosF
