module
public import RepulsiveChaos.Stress.Rest.Assemble

/-! `excursion_budget_facts`, moved verbatim from `Stress/Setting.lean`, downstream of its proof. -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal

/-- D2: V2/coarea yields actual finite level budgets and a continuous prefix excursion budget.
Constants absolute for modulus. -/
theorem excursion_budget_facts :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      (∀ s ∈ Icc 0 p.T, excursionBudget p a s < ⊤) ∧
      (∀ d : ℕ, d=1 ∨ d=2 → ∀ (P : CoordinateProj d) H s,
        speedScale p H → s ∈ Icc 0 p.T → ∀ c : FrameTests d, c.Valid →
        AEMeasurable (fun rho => levelBudget p a P H s rho c (fun _ _ _ => True))
          (volume.restrict (Icc (1/2:ℝ) 1)) ∧
        ∀ rho ∈ Icc (1/2:ℝ) 1, levelBudget p a P H s rho c (fun _ _ _ => True) < ⊤) ∧
      (∀ s t, 0 ≤ s → s ≤ t → t ≤ p.T →
        excursionBudget p a s ≤ excursionBudget p a t ∧
        (excursionBudget p a t).toReal-(excursionBudget p a s).toReal ≤
          C*p.lam*(∫ u in Ioc s t, ∑ i, ∑ j ∈ Finset.Ioi i, ‖relV a u i j‖)) ∧
      ContinuousOn (budgetZ p a) (Icc 0 p.T) ∧ budgetZ p a 0 = p.k := by
  exact StressRest.excursion_budget_facts_assembly

end RepulsiveChaos
