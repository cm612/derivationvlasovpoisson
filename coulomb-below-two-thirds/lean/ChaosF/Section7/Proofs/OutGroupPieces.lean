module

public import ChaosF.Section7.Proofs.OutGroupPartition

/-! # Impulse partitions for a finite family of groups -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set

/-- Partition each density with a common cap on the impulse of a piece.
The count over the chosen groups is bounded by the group count plus the
total impulse divided by the cap. -/
theorem out_group_pieces {ι : Type} (S : Finset ι) {a b d h P : ℝ}
    (hab : a ≤ b) (hd : 0 < d) (hh : 0 < h) (F : ι → ℝ → ℝ)
    (hc : ∀ i, ContinuousOn (F i) (Icc a b)) (hn : ∀ i, ∀ x ∈ Icc a b, 0 ≤ F i x)
    (hcS : (S.card : ℝ) ≤ P) (he : h * (∑ i ∈ S, ∫ u in a..b, F i u) ≤ d * P) :
    ∃ (n : ι → ℕ) (s : ι → ℕ → ℝ), (∑ i ∈ S, (n i : ℝ)) ≤ 2 * P ∧
      (∀ i, ∀ j < n i, a ≤ s i j ∧ s i j ≤ s i (j + 1) ∧ s i (j + 1) ≤ b ∧
        (∫ u in s i j..s i (j + 1), F i u) ≤ d / h) ∧
      (∀ i, ∀ u ∈ Icc a b, ∃ j < n i, u ∈ Icc (s i j) (s i (j + 1))) ∧
      (∀ i, ∑ j ∈ Finset.range (n i), (s i (j + 1) - s i j) = b - a) := by
  choose n s hleft hright hcount hpieces hcover using
    fun i => out_group_partition hab hd hh (F i) (hc i) (hn i)
  refine ⟨n, s, ?_, hpieces, hcover, ?_⟩
  · have himpulse : h * (∑ i ∈ S, ∫ u in a..b, F i u) / d ≤ P :=
      (div_le_iff₀ hd).2 (by simpa only [mul_comm P d] using he)
    calc
      (∑ i ∈ S, (n i : ℝ)) ≤ ∑ i ∈ S, (1 + h * (∫ u in a..b, F i u) / d) :=
        Finset.sum_le_sum fun i _ => hcount i
      _ = (S.card : ℝ) + h * (∑ i ∈ S, ∫ u in a..b, F i u) / d := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
        simp
      _ ≤ 2 * P := by linarith
  · intro i
    rw [Finset.sum_range_sub, hright i, hleft i]

end ChaosF.Proofs
