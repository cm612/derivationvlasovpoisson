module

public import ChaosF.Section7.Proofs.ArrWeightedMainTail

/-! # Passing from a single receiver to a weighted family -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set

lemma arr_weighted_sum {α : Type} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    {W K : ℝ} (ht : ∑ i, w i ≤ W) (hK : 0 ≤ K) (F : Fin n → α → ℝ)
    (h : ∀ i, Measurable (F i) ∧ (∃ M, ∀ Z, |F i Z| ≤ M) ∧ (∫ Z, F i Z ∂μ) ≤ K) :
    let S := fun Z => ∑ i, w i * F i Z
    Measurable S ∧ (∃ M, ∀ Z, |S Z| ≤ M) ∧ (∫ Z, S Z ∂μ) ≤ W * K := by
  intro S
  choose M hM using fun i => (h i).2.1
  refine ⟨Finset.measurable_sum _ (fun i _ => measurable_const.mul (h i).1), ?_, ?_⟩
  · refine ⟨∑ i, w i*M i, fun Z => (Finset.abs_sum_le_sum_abs _ _).trans ?_⟩
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul, abs_of_nonneg (hw i)]
    exact mul_le_mul_of_nonneg_left (hM i Z) (hw i)
  · have hi (i : Fin n) : Integrable (F i) μ :=
      Integrable.of_bound (h i).1.aestronglyMeasurable (M i)
        (Filter.Eventually.of_forall fun Z => by rw [Real.norm_eq_abs]; exact hM i Z)
    unfold S
    rw [integral_finsetSum _ (fun i _ => (hi i).const_mul (w i))]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ht hK)
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (h i).2.2 (hw i)

end ChaosF.Proofs
