module

public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Data.Fintype.BigOperators

/-! # Finite splitting of translated visit rows

The multiplier gate need not be continuous. Separate it into fixed choices
before estimating a simultaneous visit event.
-/

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set
open scoped ENNReal

/-- With one factor of two per tested row, the gate can be dropped after
choosing branches. The translated branch retains its coarse eligibility. -/
theorem hat_tests_branch_measure {X : Type*} [MeasurableSpace X]
    {n : ℕ} (μ : Measure X) (gate : Fin n → X → Bool)
    (eligible : Fin n → Prop) (hgate : ∀ e x, gate e x = true → eligible e)
    (visit : Fin n → Bool → X → Prop) (B : ℝ≥0∞)
    (hB : ∀ b : Fin n → Bool, (∀ e, b e = true → eligible e) →
      μ {x | ∀ e, visit e (b e) x} ≤ B) :
    μ {x | ∀ e, visit e (gate e x) x} ≤ (2 : ℝ≥0∞) ^ n * B := by
  classical
  let A : (Fin n → Bool) → Set X := fun b =>
    if ∀ e, b e = true → eligible e then {x | ∀ e, visit e (b e) x} else ∅
  have hsub : {x | ∀ e, visit e (gate e x) x} ⊆ ⋃ b, A b := by
    intro x hx
    refine mem_iUnion.mpr ⟨fun e => gate e x, ?_⟩
    have hg : ∀ e, gate e x = true → eligible e := fun e he => hgate e x he
    unfold A
    rw [ite_eq_left hg]
    exact hx
  have hA (b : Fin n → Bool) : μ (A b) ≤ B := by
    by_cases h : ∀ e, b e = true → eligible e
    · unfold A
      rw [ite_eq_left h]
      exact hB b h
    · unfold A
      rw [ite_eq_right h, measure_empty]
      exact bot_le
  calc
    _ ≤ μ (⋃ b, A b) := measure_mono hsub
    _ ≤ ∑' b, μ (A b) := measure_iUnion_le A
    _ ≤ ∑' _ : Fin n → Bool, B := tsum_le_tsum hA
    _ = (2 : ℝ≥0∞) ^ n * B := by
      simp [tsum_fintype, Finset.sum_const, nsmul_eq_mul]

end ChaosF.Proofs
