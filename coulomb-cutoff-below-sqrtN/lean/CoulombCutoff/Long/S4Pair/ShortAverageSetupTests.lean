module

public import CoulombCutoff.Long.S4Pair.ShortAverageEventAssembly
public import CoulombCutoff.Long.S4Pair.ShortAverageSliceBudget

/-! The fixed-time bad tests become a jointly measurable time set
on the actual stopped trajectories. -/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set
open scoped ENNReal

/-- Use the real short-average setup, rather than assuming joint
measurability of the change of variables or of the resulting tests. -/
theorem shortAvg_setup_basic_test_budget_capped {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ}
    {W : Phase → ℝ} {n : ℝ} {fin ϕ : Phase → ℝ} {Cg Cb : ℝ}
    (hP : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg) (hCb : 0 < Cb) {σcap : ℝ} (hcap : 0 < σcap) :
    ∃ c₁₀ θ : ℝ, 0 < c₁₀ ∧ 0 < θ ∧
    ∀ c₁ : ℝ, 0 < c₁ → c₁ ≤ c₁₀ → ∀ cc : ℝ, 0 < cc → cc ≤ θ*c₁ →
    ∀ σ : ℝ, 0 < σ → ∃ σ' : ℝ, 0 < σ' ∧ σ' ≤ σ ∧ σ' ≤ σcap ∧
    ∀ A : ℝ, 1 ≤ A → ∀ C₁ C₂ : ℝ, 0 < C₁ →
    ∃ CA : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ q : ShortAvgSetup ω T β c C₀ κ Cb cc c₁ σ χ W fin ϕ Cg N, ∀ B Cs M : ℝ,
      let e : PairEnv := ⟨ω, β, κ, χ, q.f, referenceDensity ϕ Cg W fin q.φ N, q.φ, q.Kε, q.ob⟩
      let tests := shortAvgBadTests e Cb cc T M C₁ C₂ (CA*lScale N^σ'*M1Long β N)
        (CA*lScale N^σ'*pLong β κ N) (CA*lScale N^σ'*(mLong β κ N*M1Long β N))
        q.tl q.Φ q.good
      let E := (fun s : ℝ × Config N => (s.1, q.Φ s.1 s.2)) ⁻¹' tests
      let d := Real.exp ((B-A)*pLong β κ N/2)
      MeasurableSet E ∧ initialLaw fin N (shortAvgTimeBudgetBad T (shortAvgStop q B Cs) E
        (ENNReal.ofReal d)) ≤ ENNReal.ofReal (T*d) := by
  obtain ⟨cA, θA, hcA, hθA, HA⟩ :=
    P_locally_lipschitz ω T β c C₀ κ χ W n fin ϕ Cg hP Cb hCb
  obtain ⟨cS, θS, hcS, hθS, HS⟩ := shortAvg_stopped_basic_tests_capped hP hCb hcap
  refine ⟨min cA cS, min θA θS, lt_min hcA hcS, lt_min hθA hθS, ?_⟩
  intro c₁ hc₁ hc₁le cc hcc hccle σ hσ
  obtain ⟨_, NA, HA⟩ := HA c₁ hc₁ (hc₁le.trans (min_le_left _ _)) cc hcc
    (hccle.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hc₁.le))
  obtain ⟨σ', hσ', hσσ', hσc, HS⟩ := HS c₁ hc₁ (hc₁le.trans (min_le_right _ _)) cc hcc
    (hccle.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hc₁.le)) σ hσ
  refine ⟨σ', hσ', hσσ', hσc, ?_⟩
  intro A hA C₁ C₂ hC₁
  obtain ⟨CA, NS, HS⟩ := HS A hA C₁ C₂ hC₁
  refine ⟨CA, max NA NS, ?_⟩
  intro N hN q B Cs M e tests E d
  have hNA := (le_max_left NA NS).trans hN
  have hNS := (le_max_right NA NS).trans hN
  have htl := (HA q.f q.φ N q.Kε q.ob q.sol hNA q.tl q.shift).1.continuousOn
  have hmeas : MeasurableSet tests :=
    shortAvg_badTests_measurable_of_datum hP q.sol e rfl q.flow htl q.good_measurable
  have hε : 0 < cutoffScale β N := capAux_cutoffScale_pos β
    ((by decide : 1 ≤ 2).trans q.sol.two_le)
  obtain ⟨_, hc, _, _⟩ := q.flow.long_facts hε q.sol.kernel
  refine ⟨hmeas.preimage (measurable_fst.prodMk hc.measurable), ?_⟩
  refine (measure_mono ?_).trans
    (HS q.f q.φ N q.Kε q.ob q.sol hNS e rfl q.tl q.shift q.Φ q.flow q.good q.maximal B M hmeas)
  intro Z hZ
  obtain ⟨ts, hts, hstop, hbad⟩ := hZ
  exact ⟨ts, hts, fun t ht => (hstop t ht).1, hbad⟩

theorem shortAvg_setup_basic_test_budget {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ}
    {W : Phase → ℝ} {n : ℝ} {fin ϕ : Phase → ℝ} {Cg Cb : ℝ}
    (hP : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg) (hCb : 0 < Cb) :
    ∃ c₁₀ θ : ℝ, 0 < c₁₀ ∧ 0 < θ ∧
    ∀ c₁ : ℝ, 0 < c₁ → c₁ ≤ c₁₀ → ∀ cc : ℝ, 0 < cc → cc ≤ θ*c₁ →
    ∀ σ : ℝ, 0 < σ → ∃ σ' : ℝ, 0 < σ' ∧ σ' ≤ σ ∧
    ∀ A : ℝ, 1 ≤ A → ∀ C₁ C₂ : ℝ, 0 < C₁ →
    ∃ CA : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ q : ShortAvgSetup ω T β c C₀ κ Cb cc c₁ σ χ W fin ϕ Cg N, ∀ B Cs M : ℝ,
      let e : PairEnv := ⟨ω, β, κ, χ, q.f, referenceDensity ϕ Cg W fin q.φ N, q.φ, q.Kε, q.ob⟩
      let tests := shortAvgBadTests e Cb cc T M C₁ C₂ (CA*lScale N^σ'*M1Long β N)
        (CA*lScale N^σ'*pLong β κ N) (CA*lScale N^σ'*(mLong β κ N*M1Long β N))
        q.tl q.Φ q.good
      let E := (fun s : ℝ × Config N => (s.1, q.Φ s.1 s.2)) ⁻¹' tests
      let d := Real.exp ((B-A)*pLong β κ N/2)
      MeasurableSet E ∧ initialLaw fin N (shortAvgTimeBudgetBad T (shortAvgStop q B Cs) E
        (ENNReal.ofReal d)) ≤ ENNReal.ofReal (T*d) := by
  obtain ⟨c₁₀, θ, hc₁₀, hθ, H⟩ :=
    shortAvg_setup_basic_test_budget_capped hP hCb (σcap := 1) zero_lt_one
  refine ⟨c₁₀, θ, hc₁₀, hθ, ?_⟩
  intro c₁ hc₁ hc₁le cc hcc hccle σ hσ
  obtain ⟨σ', hσ', hσs, _, H'⟩ := H c₁ hc₁ hc₁le cc hcc hccle σ hσ
  exact ⟨σ', hσ', hσs, H'⟩

end CoulombCutoff
