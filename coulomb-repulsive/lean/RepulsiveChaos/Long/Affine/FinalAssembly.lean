module
public import RepulsiveChaos.Stress.Setting

@[expose] public section
namespace RepulsiveChaos.LongFinal
open MeasureTheory Set
open scoped ENNReal
open Classical

/-- (LF5) Splitting of the long passages. -/
theorem levelBudget_split {n d : ℕ} (p : StressParams) (a : StressPaths n) (P : CoordinateProj d) (H s rho : ℝ)
    (tests : FrameTests d) (s₁ s₂ : Fin n → Fin n → ℝ × ℝ → Prop) :
    levelBudget p a P H s rho tests s₁ ≤
      levelBudget p a P H s rho tests (fun i j e => s₁ i j e ∧ s₂ i j e) +
        levelBudget p a P H s rho tests (fun i j e => s₁ i j e ∧ ¬ s₂ i j e) := by
  unfold levelBudget
  dsimp only
  rw [← mul_add]
  gcongr
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← tsum_add]
  refine tsum_le_tsum fun e => ?_
  by_cases hr : retainedExcursion a H s rho i j e ∧ s₁ i j e
  · by_cases hs2 : s₂ i j e
    · have h1 : retainedExcursion a H s rho i j e ∧ (s₁ i j e ∧ s₂ i j e) := ⟨hr.1, hr.2, hs2⟩
      have h2 : ¬ (retainedExcursion a H s rho i j e ∧ (s₁ i j e ∧ ¬ s₂ i j e)) :=
        fun h => h.2.2 hs2
      rw [ite_eq_left hr, ite_eq_left h1, ite_eq_right h2, add_zero]
    · have h1 : ¬ (retainedExcursion a H s rho i j e ∧ (s₁ i j e ∧ s₂ i j e)) :=
        fun h => hs2 h.2.2
      have h2 : retainedExcursion a H s rho i j e ∧ (s₁ i j e ∧ ¬ s₂ i j e) := ⟨hr.1, hr.2, hs2⟩
      rw [ite_eq_left hr, ite_eq_right h1, ite_eq_left h2, zero_add]
  · rw [ite_eq_right hr]
    exact zero_le

end RepulsiveChaos.LongFinal
