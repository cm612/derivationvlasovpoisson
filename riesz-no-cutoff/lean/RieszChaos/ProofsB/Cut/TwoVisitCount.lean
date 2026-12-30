module

public import RieszChaos.ProofsB.Cut.TwoVisitSwitch

/-! # Counting tree and triangle configurations -/

@[expose] public section
namespace RieszChaos.ProofsB

open scoped ENNReal BigOperators

/-- Two distinct third labels give four free labels. A shared third label gives three. -/
theorem cut_twoVisit_count {N : ℕ} (W : Fin N → Fin N → Fin N → Fin N → ℝ≥0∞)
    (A B : ℝ≥0∞)
    (htree : ∀ (i j k l : Fin N), i < j → k ∈ predictionIndexSet i j →
      l ∈ predictionIndexSet i j → k ≠ l → W i j k l ≤ A)
    (htriangle : ∀ (i j k : Fin N), i < j → k ∈ predictionIndexSet i j → W i j k k ≤ B) :
    (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
      ∑ k ∈ predictionIndexSet i j, ∑ l ∈ predictionIndexSet i j, W i j k l) ≤
      (N : ℝ≥0∞) ^ 4 * A + (N : ℝ≥0∞) ^ 3 * B := by
  have hcard (s : Finset (Fin N)) : (s.card : ℝ≥0∞) ≤ N := by
    have h : s.card ≤ N := by simpa using s.card_le_univ
    exact_mod_cast h
  have hconst (s : Finset (Fin N)) (a : ℝ≥0∞) :
      (∑ _ ∈ s, a) ≤ (N : ℝ≥0∞) * a := by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_left (hcard s) _
  have hl (i j k : Fin N) (hij : i < j) (hk : k ∈ predictionIndexSet i j) :
      (∑ l ∈ predictionIndexSet i j, W i j k l) ≤ (N : ℝ≥0∞) * A + B := by
    rw [← Finset.sum_erase_add _ _ hk]
    refine add_le_add ((Finset.sum_le_sum fun l hl => ?_).trans (hconst _ A))
      (htriangle i j k hij hk)
    exact htree i j k l hij hk (Finset.mem_of_mem_erase hl)
      (Finset.ne_of_mem_erase hl).symm
  calc
    _ ≤ (N : ℝ≥0∞) * ((N : ℝ≥0∞) * ((N : ℝ≥0∞) * ((N : ℝ≥0∞) * A + B))) := by
      refine (Finset.sum_le_sum fun i _ => ?_).trans (hconst _ _)
      refine (Finset.sum_le_sum fun j hj => ?_).trans (hconst _ _)
      refine (Finset.sum_le_sum fun k hk => ?_).trans (hconst _ _)
      exact hl i j k (Finset.mem_filter.mp hj).2 hk
    _ = _ := by ring

end RieszChaos.ProofsB
