module

public import ChaosF.Section9.Proofs.LngCSlowPenalty
public import ChaosF.Section9.Proofs.LngCSlowDefs

/-! Pool the oriented near errors, keeping the unordered sparse contribution. -/

@[expose] public section

namespace ChaosF.Proofs

open Classical

lemma lngC_slow_pool {N : ℕ} {S A : Finset (Fin N)} (hSA : S ⊆ A)
    (Y T P : Fin N → Fin N → ℝ) (hT : ∀ i l, 0 ≤ T i l) (hP : ∀ i l, 0 ≤ P i l)
    (h : ∀ i ∈ S, ∀ l ∈ S, |Y i l| ≤ T i l + (P i l + P l i)) :
    |∑ i ∈ S, ∑ l ∈ S, if i < l then Y i l else 0| ≤
      (∑ i ∈ A, ∑ l ∈ A, if i < l then T i l else 0) + 2 * ∑ i ∈ S, ∑ l ∈ S, P i l := by
  let V (i l : Fin N) := if i < l then T i l else 0
  have hv (i l) : 0 ≤ V i l := by unfold V; split_ifs; exact hT i l; exact le_rfl
  have hmono : ∑ i ∈ S, ∑ l ∈ S, V i l ≤ ∑ i ∈ A, ∑ l ∈ A, V i l := by
    exact (Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg hSA
      (fun l _ _ => hv i l)).trans (Finset.sum_le_sum_of_subset_of_nonneg hSA
        (fun i _ _ => Finset.sum_nonneg fun l _ => hv i l))
  calc
    _ ≤ ∑ i ∈ S, ∑ l ∈ S, (V i l + (P i l + P l i)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl => ?_))
      unfold V
      split_ifs
      · exact h i hi l hl
      · rw [abs_zero, zero_add]
        exact add_nonneg (hP _ _) (hP _ _)
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib]
      rw [show (∑ i ∈ S, ∑ l ∈ S, P l i) = ∑ i ∈ S, ∑ l ∈ S, P i l from Finset.sum_comm,
          ← two_mul]
      exact add_le_add hmono le_rfl

end ChaosF.Proofs
