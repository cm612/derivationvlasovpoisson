module
public import RepulsiveChaos.Stress.Pressure
public import RepulsiveChaos.Stress.Rest.Growing.Defs
public import RepulsiveChaos.Stress.Rest.Growing.Transition
public import RepulsiveChaos.Stress.Rest.Growing.Assembly
public import RepulsiveChaos.Stress.Rest.Removable.Defs
public import RepulsiveChaos.Stress.Rest.Removable.NominalAssembly
public import RepulsiveChaos.Stress.Rest.Removable.JumpTransition

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal


/-- D14: Corollary growing. Input is proved by G13. All constants are fixed before
the trajectories, the increasing sublist and the test. -/
theorem growing_work_bound (D Delta sigma B delta' Cinput Cscore : ℝ)
    (hDelta : 0 < Delta) (hD : 0 < D) (hsigma : 0 < sigma) (hsigma' : sigma < 1)
    (hB : 0 ≤ B) (hd' : 0 ≤ delta') (hd'' : delta' < Delta/2)
    (hC : 0 < Cinput) (hscore : 0 ≤ Cscore) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
      prefixInput p a delta' Cinput → ∀ m : ℝ → Finset (Fin n), GrowingList p m →
      growingImpulse p a m ≤ C*Real.sqrt p.lam*(p.k:ℝ)^2 ∧
      ∀ g : ℝ × Phase → ℝ, StressScore p Cscore g →
        |signedGrowingWork p a m g| ≤ C*workScale p delta' := by
  exact growing_work_bound_of D Delta sigma B delta' Cinput Cscore hDelta hD hsigma hsigma' hB hd' hd'' hC hscore (growing_transition_budget sigma B hsigma hsigma' hB)

/-- D15: arbitrary removals, including coincident times and entries (integrated
work independent of values at finitely many event times). Exterior impulse
bound comes from B5 after rescaling. -/
theorem removable_work_bound (D Delta sigma B delta' Cinput Cbump Cext : ℝ)
    (hDelta : 0 < Delta) (hD : 0 < D) (hsigma : 0 < sigma) (hsigma' : sigma < 1)
    (hB : 0 ≤ B) (hd' : 0 ≤ delta') (hd'' : delta' < Delta/2)
    (hC : 0 < Cinput) (hbump : 0 ≤ Cbump) (hext : 0 ≤ Cext) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
      (p.k:ℝ) ≤ p.T → prefixInput p a delta' Cinput →
      ∀ m : ℝ → Finset (Fin n), GrowingList p m → growingExterior p a m ≤ Cext*p.k →
      ∀ b : RemovableBumps, b.Valid p Cbump →
      |signedGrowingWork p a m (removableTest p b)| ≤ C*workScale p delta' := by
  exact removable_work_bound_of_jump D Delta sigma B delta' Cinput Cbump Cext hDelta hD hsigma hsigma' hB hd' hd'' hC hbump hext (StressRest.jump_transition sigma B hsigma hsigma' hB)

end RepulsiveChaos
