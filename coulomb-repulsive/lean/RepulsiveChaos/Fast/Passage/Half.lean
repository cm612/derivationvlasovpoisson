module
public import RepulsiveChaos.Fast.Passage.Assemble

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

theorem fast_passage_bound_half (D Delta sigma B : ℝ) (hD : 0 < D) (hDelta : 0 < Delta)
    (hσ : 0 < sigma) (hσ' : sigma ≤ 1/2) (hB : 0 ≤ B) :
    ∃ c C A : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ,
    ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    p.T ≤ (p.N:ℝ)^(1/2:ℝ) → ∀ (P : CoordinateProj d) H s rho,
    (d=1 ∨ d=2) → speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 →
    ∀ tests : FrameTests d, tests.Valid →
    levelBudget p a P H s rho tests (fun i j e => fastPassage p a H c i j e) ≤
      ENNReal.ofReal (C*(logScale p.N)^A*
        ((p.N:ℝ)^(p.sigma/2)*Real.sqrt p.lam*(stressJReal p a s)^(3/2:ℝ)+
          p.lam*(stressJReal p a s)^2)) := by
  have hsσ : sigma < 1 := by linarith
  obtain ⟨c,K,hc,hc1,hK,hgeom⟩ := fast_geometryAt_exists
  obtain ⟨Ci,Ai,hCi,hAi,Ni,hi⟩ := fast_impact_budget_half_at D Delta sigma B hD hDelta hσ hσ' hB c K hc hc1 hK hgeom
  have hImpact : ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
      p.T ≤ (p.N:ℝ)^(1/2:ℝ) → ∀ H s rho, speedScale p H → s ∈ Icc 0 p.T →
      rho ∈ Icc (1/2:ℝ) 1 → stressJ p a s < ⊤ →
      ENNReal.ofReal (ell p H)*(∑ i,∑ j ∈ Finset.Ioi i,∑' e : ℝ × ℝ,
        if retainedExcursion a H s rho i j e ∧ fastPassage p a H c i j e ∧ fastExteriorGood a H c i j e then
          ENNReal.ofReal (impactParameter a H i j e+excursionDirection a H i j e) else 0) ≤
      ENNReal.ofReal (C*(logScale p.N)^A*((p.N:ℝ)^(p.sigma/2)*Real.sqrt p.lam*(stressJReal p a s)^(3/2:ℝ)+
        p.lam*(stressJReal p a s)^2)) :=
    ⟨Ci,Ai,hCi,hAi,Ni,fun p a hp hN ha hT H s rho hH hs hrho _ => hi p a hp hN ha hT H s rho hH hs hrho⟩
  obtain ⟨C,A,hC,hA,N₀,h⟩ := fast_passage_budget_of_impact D Delta sigma B hD hDelta hσ hσ' hB c K hc hc1 hK hgeom hImpact
  obtain ⟨Cj,hCj,Nj,hj⟩ := stress_action_bound D Delta sigma B hDelta hD hσ hsσ hB
  refine ⟨c,C,A,hc,hc1,hC,hA,max N₀ Nj,?_⟩
  intro n d p a hp hN ha hT P H s rho hd hH hs hrho
  exact h p a hp ((le_max_left _ _).trans hN) ha hT P H s rho hd hH hs hrho (hj p a hp ((le_max_right _ _).trans hN) ha s hs).2.1

end RepulsiveChaos
