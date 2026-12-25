module
public import RepulsiveChaos.Stress.Pressure

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology Classical
open scoped ENNReal

/-- The scalar inequality underlying DB3, before choosing the height scale. -/
theorem small_cell_weight_scalar (η ell k U : ℝ) (hk : 0 < k) (hell : 0 < ell)
    (hη : 0 < η) (hU : (1/2)*Real.sqrt (η/(k*ell)) ≤ U) :
    η/U^2 ≤ 4*k*ell := by
  have hp : 0 < η/(k*ell) := div_pos hη (mul_pos hk hell)
  have hs : 0 < Real.sqrt (η/(k*ell)) := Real.sqrt_pos.2 hp
  have hU0 : 0 < U := lt_of_lt_of_le (by positivity) hU
  have hsq := Real.sq_sqrt hp.le
  have hle : η/(k*ell) ≤ 4*U^2 := by nlinarith [sq_nonneg (2*U-Real.sqrt (η/(k*ell)))]
  rw [div_le_iff₀ (by positivity : 0 < k*ell)] at hle
  rw [div_le_iff₀ (sq_pos_of_pos hU0)]
  nlinarith

/-- DB10, including the degenerate case ell ≤ 0 in the unrestricted statement. -/
theorem levelBudget_le_count {n d : ℕ} (p : StressParams) (a : StressPaths n) (P : CoordinateProj d)
    (H s rho C0 : ℝ) (tests : FrameTests d) (select : Fin n → Fin n → ℝ × ℝ → Prop)
    (hC0 : 0 ≤ C0)
    (hcost : ∀ i j e, i < j → excursionDirection a H i j e + excursionAffine a P H tests i j e ≤ C0) :
    levelBudget p a P H s rho tests select ≤
      ENNReal.ofReal (ell p H * C0) * ∑ i, ∑ j ∈ Finset.Ioi i, ∑' e : ℝ × ℝ,
        (if retainedExcursion a H s rho i j e ∧ select i j e then (1 : ℝ≥0∞) else 0) := by
  unfold levelBudget
  by_cases he : 0 ≤ ell p H
  · rw [ENNReal.ofReal_mul he,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ bot_le
    simp_rw [Finset.mul_sum,← ENNReal.tsum_mul_left]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j hj
    apply ENNReal.tsum_le_tsum
    intro e
    by_cases h : retainedExcursion a H s rho i j e ∧ select i j e
    · simp [h]
      exact ENNReal.ofReal_le_ofReal (hcost i j e (Finset.mem_Ioi.mp hj))
    · simp [h]
  · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge he),zero_mul]
    exact bot_le

/-- DB9 with the log factor actually supplied by stress_three_budgets.
This is sufficient for the existing logarithmic long-discard conclusion. -/
theorem budgets_le_J_sq_log (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a → ∀ s ∈ Icc 0 p.T,
      budgetE a s ≤ B * p.k ∧ budgetB p a s + p.k * budgetE a s ≤ C * logScale p.N * (stressJReal p a s)^2 := by
  obtain ⟨C,hC,N,hbud⟩ := stress_three_budgets D Delta sigma B hDelta hD hσ (by linarith) hB
  obtain ⟨C',hC',N',hact⟩ := stress_action_bound D Delta sigma B hDelta hD hσ (by linarith) hB
  refine ⟨C+B,by positivity,max N N',?_⟩
  intro n p a hp hN ha s hs
  have hbb := (hbud p a hp ((le_max_left _ _).trans hN) ha s hs).1
  have hJ := (hact p a hp ((le_max_right _ _).trans hN) ha s hs).2.2
  have hE := StressRest.budgetE_le p a ha hs
  have hb : p.extBound = B := hp.2.2.2
  rw [hb] at hE
  refine ⟨hE,?_⟩
  have hk : (0:ℝ) ≤ p.k := by positivity
  have hJ0 : 0 ≤ stressJReal p a s := hk.trans hJ
  have hL : 1 ≤ logScale p.N := pressure_logScale_one_le p ha.valid
  have hE' := mul_le_mul_of_nonneg_left hE hk
  have hJ' : (p.k:ℝ)^2 ≤ (stressJReal p a s)^2 := by nlinarith
  have hB' := mul_le_mul_of_nonneg_left hJ' hB
  have hB'' := mul_le_mul_of_nonneg_left hL (mul_nonneg hB (sq_nonneg (stressJReal p a s)))
  nlinarith

end RepulsiveChaos
