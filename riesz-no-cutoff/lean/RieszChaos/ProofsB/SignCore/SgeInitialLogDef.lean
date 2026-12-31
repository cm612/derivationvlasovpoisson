module

public import RieszChaos.ProofsB.Cut.CutMicroRows

@[expose] public section

open Set
open scoped ContDiff

namespace RieszChaos.ProofsB

/-- The initial mixture has smooth positive densities and finite log jets
which grow at most by any positive power of the row size. -/
def SgeInitialLog (D : CutTrial) : Prop :=
  ∀ J : ℕ, ∀ {κ : ℝ}, 0 < κ →
    (∀ N : ℕ, 1 ≤ N → (∀ z, 0 < D.F N 0 z) ∧ ContDiff ℝ ∞ (D.F N 0)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ z, ∀ j : ℕ, 1 ≤ j → j ≤ J →
      ‖iteratedFDeriv ℝ j (fun w => Real.log (D.F N 0 w)) z‖ ≤ C * (N : ℝ)^κ

end RieszChaos.ProofsB
