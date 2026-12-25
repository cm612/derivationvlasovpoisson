module
public import RepulsiveChaos.Long.Discard.Assembly

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal

/-- G4: all boundary/exterior/fast-observer/velocity-variation exclusions
charged by D4, D10, D11 and G3 incidence. -/
theorem long_discard_budget (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    ∀ (P : CoordinateProj d) H s rho, (d=1 ∨ d=2) → speedScale p H →
    s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 → ∀ tests : FrameTests d, tests.Valid →
    levelBudget p a P H s rho tests (fun i j e =>
      longPassage p a H s i e ∧ ¬cleanLong p a H s i j e) ≤
      ENNReal.ofReal (C*(logScale p.N)^A*ell p H*(stressJReal p a s)^2) := by
  exact long_discard_budget_proof D Delta sigma B hD hDelta hσ hσ' hB

end RepulsiveChaos
