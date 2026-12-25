module

public import ChaosF.Section9.Proofs.LngCPartRound

/-! # Repeated greedy rounds cover all targets -/

@[expose] public section

namespace ChaosF.Proofs

theorem lngC_part_sample {ι α : Type} [DecidableEq α] (I : Finset ι) (L : Finset ℕ)
    (X : ℕ → Finset α) (F : ι → ℕ → Finset α)
    (hF : ∀ i ∈ I, ∀ l ∈ L, F i l ⊆ X l) (k Ω m : ℕ)
    (hΩ : ∀ l ∈ L, (X l).card ≤ Ω) (hpos : 0 < Ω)
    (hh : ∀ i ∈ I, Ω ≤ k * (∑ l ∈ L, (F i l).card)) (hm : I.card < 2^m) :
    ∃ S : ℕ → Finset α, (∀ l ∈ L, S l ⊆ X l ∧ (S l).card ≤ m*k) ∧
      ∀ i ∈ I, ∃ l ∈ L, ∃ j ∈ S l, j ∈ F i l := by
  induction m generalizing I with
  | zero =>
      have hz : I.card = 0 := by simpa only [pow_zero, Nat.lt_one_iff] using hm
      rw [Finset.card_eq_zero.mp hz]
      exact ⟨fun _ => ∅, by simp, by simp⟩
  | succ m ih =>
      obtain ⟨S, hS, R, hRI, hhit, hbudget⟩ := lngC_part_round I L X F hF k Ω hΩ
      have hsum : Ω * R.card ≤ k * (∑ i ∈ R, ∑ l ∈ L, (F i l).card) := by
        simpa only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, ← Finset.mul_sum, mul_comm R.card Ω]
          using (Finset.sum_le_sum (s := R) fun i hi => hh i (hRI hi))
      have hcard : R.card ≤ I.card - R.card :=
        Nat.le_of_mul_le_mul_left (hsum.trans hbudget) hpos
      have hsmall : R.card < 2^m := by
        rw [pow_succ] at hm
        have hle := Finset.card_le_card hRI
        omega
      obtain ⟨V, hV, hVr⟩ := ih R (fun i hi => hF i (hRI hi)) (fun i hi => hh i (hRI hi)) hsmall
      refine ⟨fun l => V l ∪ S l, ?_, ?_⟩
      · intro l hl
        refine ⟨Finset.union_subset (hV l hl).1 (hS l hl).1, ?_⟩
        rw [Nat.succ_mul]
        exact (Finset.card_union_le _ _).trans (add_le_add (hV l hl).2 (hS l hl).2)
      · intro i hi
        by_cases hir : i ∈ R
        · obtain ⟨l, hl, j, hj, hji⟩ := hVr i hir
          exact ⟨l, hl, j, Finset.mem_union_left _ hj, hji⟩
        · obtain ⟨l, hl, j, hj, hji⟩ := hhit i hi hir
          exact ⟨l, hl, j, Finset.mem_union_right _ hj, hji⟩

end ChaosF.Proofs
