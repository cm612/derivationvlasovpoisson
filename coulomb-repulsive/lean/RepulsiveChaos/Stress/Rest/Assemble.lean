module
public import RepulsiveChaos.Stress.Rest.Continuity
public import RepulsiveChaos.Fast.Count.Basic

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressRest
open MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal

/-- A8: unconditional quantitative increment of the level budget. -/
theorem levelBudget_increment :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      ∀ {H s t : ℝ}, speedScale p H → 0 ≤ s → s ≤ t → t ≤ p.T →
      ∀ (P : CoordinateProj d) (c : FrameTests d), c.Valid →
      (∫⁻ rho in Icc (1 / 2 : ℝ) 1, levelBudget p a P H t rho c (fun _ _ _ => True)) ≤
        (∫⁻ rho in Icc (1 / 2 : ℝ) 1, levelBudget p a P H s rho c (fun _ _ _ => True)) +
          ENNReal.ofReal (C * p.lam * ∫ u in Ioc s t, ∑ i, ∑ j ∈ Finset.Ioi i, ‖relV a u i j‖) := by
  obtain ⟨C,hC,hcost⟩ := FastProofs.excursion_cost_le
  have hC0 : 0 < C := by linarith
  refine ⟨C,hC0,?_⟩
  intro n d p a ha H s t hH hs hst ht P c hc
  exact levelBudget_increment_of_cost p a ha hH hs hst ht P c hc hC0.le
    (fun i j hij e => hcost p a ha P H t 1 hH c hc i j e hij)

/-- A9: unconditional uniform bound on the excursion supremum. -/
theorem excursionBudget_lt_top :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      ∀ s ∈ Icc 0 p.T, excursionBudget p a s ≤ ENNReal.ofReal (C * p.lam * (p.k : ℝ) ^ 2 * (p.N : ℝ) ^ (2 * p.D)) := by
  obtain ⟨C,hC,hcost⟩ := FastProofs.excursion_cost_le
  have hC0 : 0 < C := by linarith
  refine ⟨4*C,by positivity,?_⟩
  intro n p a ha s hs
  exact excursionBudget_uniform_of_count p a ha hC0.le hcost FastProofs.retained_card_le hs

/-- A10: unconditional monotonicity and real-valued increment. -/
theorem excursionBudget_mono_increment :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      ∀ s t, 0 ≤ s → s ≤ t → t ≤ p.T →
        excursionBudget p a s ≤ excursionBudget p a t ∧
        (excursionBudget p a t).toReal - (excursionBudget p a s).toReal ≤
          C * p.lam * (∫ u in Ioc s t, ∑ i, ∑ j ∈ Finset.Ioi i, ‖relV a u i j‖) := by
  obtain ⟨C,hC,hcost⟩ := FastProofs.excursion_cost_le
  have hC0 : 0 < C := by linarith
  refine ⟨C,hC0,?_⟩
  intro n p a ha s t hs hst ht
  exact excursionBudget_increment_of_bounds p a ha hC0.le hcost FastProofs.retained_card_le hs hst ht

/-- A14. Exact D2 conclusion, independent of the other stress estimates. -/
theorem excursion_budget_facts_assembly :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      (∀ s ∈ Icc 0 p.T, excursionBudget p a s < ⊤) ∧
      (∀ d : ℕ, d = 1 ∨ d = 2 → ∀ (P : CoordinateProj d) H s,
        speedScale p H → s ∈ Icc 0 p.T → ∀ c : FrameTests d, c.Valid →
        AEMeasurable (fun rho => levelBudget p a P H s rho c (fun _ _ _ => True))
          (volume.restrict (Icc (1 / 2 : ℝ) 1)) ∧
        ∀ rho ∈ Icc (1 / 2 : ℝ) 1, levelBudget p a P H s rho c (fun _ _ _ => True) < ⊤) ∧
      (∀ s t, 0 ≤ s → s ≤ t → t ≤ p.T →
        excursionBudget p a s ≤ excursionBudget p a t ∧
        (excursionBudget p a t).toReal - (excursionBudget p a s).toReal ≤
          C * p.lam * (∫ u in Ioc s t, ∑ i, ∑ j ∈ Finset.Ioi i, ‖relV a u i j‖)) ∧
      ContinuousOn (budgetZ p a) (Icc 0 p.T) ∧ budgetZ p a 0 = p.k := by
  obtain ⟨C,hC,hcost⟩ := FastProofs.excursion_cost_le
  have hC0 : 0 < C := by linarith
  exact ⟨C,hC0,excursion_budget_facts_of_bounds hC0 hcost FastProofs.retained_card_le⟩

end RepulsiveChaos.StressRest
