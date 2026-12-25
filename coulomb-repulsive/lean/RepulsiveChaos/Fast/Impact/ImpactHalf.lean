module
public import RepulsiveChaos.Fast.Impact.ImpactAssemble

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

-- These wrappers use the existing D3a action input; this is the only
-- outstanding transitive proof dependency, not a new axiom.
theorem fast_impact_budget_half_at (D Delta sigma B : ℝ) (hD : 0 < D) (hDelta : 0 < Delta)
    (hσ : 0 < sigma) (hσ' : sigma ≤ 1/2) (hB : 0 ≤ B)
    (c K : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (hK : 1 ≤ K) (hgeom : FastGeometryAt c K) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ,
    ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    p.T ≤ (p.N:ℝ)^(1/2:ℝ) → ∀ H s rho, speedScale p H → s ∈ Icc 0 p.T →
    rho ∈ Icc (1/2:ℝ) 1 →
      ENNReal.ofReal (ell p H) *
      (∑ i, ∑ j ∈ Finset.Ioi i, ∑' e : ℝ × ℝ,
        if retainedExcursion a H s rho i j e ∧ fastPassage p a H c i j e ∧
          fastExteriorGood a H c i j e then
          ENNReal.ofReal (impactParameter a H i j e+excursionDirection a H i j e)
        else 0) ≤ ENNReal.ofReal (C*(logScale p.N)^A*
        ((p.N:ℝ)^(p.sigma/2)*Real.sqrt p.lam*(stressJReal p a s)^(3/2:ℝ)+
          p.lam*(stressJReal p a s)^2)) := by
  have hsσ : sigma < 1 := by linarith
  obtain ⟨Cb,hCb,Nb,hb⟩ := stress_three_budgets D Delta sigma B hDelta hD hσ hsσ hB
  have hBudget : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
      ∀ s ∈ Icc 0 p.T, budgetW p a s ≤ C*logScale p.N*p.lam*(stressJReal p a s)^2 ∧
        budgetT p a s ≤ C*Real.sqrt p.lam*(stressJReal p a s)^(3/2:ℝ) :=
    ⟨Cb,hCb,Nb,fun p a hp hN ha s hs => (hb p a hp hN ha s hs).2⟩
  obtain ⟨C,A,hC,hA,N₀,h⟩ := fast_impact_budget_of_inputs D Delta sigma B hD hDelta hσ hσ' hB c K hc hc1 hK hgeom
    cube_pressure_bound hBudget
  obtain ⟨Cj,hCj,Nj,hj⟩ := stress_action_bound D Delta sigma B hDelta hD hσ hsσ hB
  refine ⟨C,A,hC,hA,max N₀ Nj,?_⟩
  intro n p a hp hN ha hT H s rho hH hs hrho
  exact h p a hp ((le_max_left _ _).trans hN) ha hT H s rho hH hs hrho (hj p a hp ((le_max_right _ _).trans hN) ha s hs).2.1

theorem fast_impact_budget_half (D Delta sigma B : ℝ) (hD : 0 < D) (hDelta : 0 < Delta)
    (hσ : 0 < sigma) (hσ' : sigma ≤ 1/2) (hB : 0 ≤ B) :
    ∃ c C A : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ,
    ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    p.T ≤ (p.N:ℝ)^(1/2:ℝ) → ∀ H s rho, speedScale p H → s ∈ Icc 0 p.T →
    rho ∈ Icc (1/2:ℝ) 1 →
      ENNReal.ofReal (ell p H) *
      (∑ i, ∑ j ∈ Finset.Ioi i, ∑' e : ℝ × ℝ,
        if retainedExcursion a H s rho i j e ∧ fastPassage p a H c i j e ∧
          fastExteriorGood a H c i j e then
          ENNReal.ofReal (impactParameter a H i j e+excursionDirection a H i j e)
        else 0) ≤ ENNReal.ofReal (C*(logScale p.N)^A*
        ((p.N:ℝ)^(p.sigma/2)*Real.sqrt p.lam*(stressJReal p a s)^(3/2:ℝ)+
          p.lam*(stressJReal p a s)^2)) := by
  obtain ⟨c,K,hc,hc1,hK,hgeom⟩ := fast_geometryAt_exists
  obtain ⟨C,A,hC,hA,N₀,h⟩ := fast_impact_budget_half_at D Delta sigma B hD hDelta hσ hσ' hB c K hc hc1 hK hgeom
  exact ⟨c,C,A,hc,hc1,hC,hA,N₀,h⟩

end RepulsiveChaos
