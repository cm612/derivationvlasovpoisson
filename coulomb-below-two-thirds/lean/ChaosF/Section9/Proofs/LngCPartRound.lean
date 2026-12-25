module

public import ChaosF.Section9.Proofs.LngCPartPick

/-! # One round of greedy selection across the slabs -/

@[expose] public section

namespace ChaosF.Proofs

theorem lngC_part_round {ι α : Type} [DecidableEq α] (I : Finset ι) (L : Finset ℕ)
    (X : ℕ → Finset α) (F : ι → ℕ → Finset α)
    (hF : ∀ i ∈ I, ∀ l ∈ L, F i l ⊆ X l) (k Ω : ℕ) (hΩ : ∀ l ∈ L, (X l).card ≤ Ω) :
    ∃ S : ℕ → Finset α, (∀ l ∈ L, S l ⊆ X l ∧ (S l).card ≤ k) ∧
      ∃ R ⊆ I, (∀ i ∈ I, i ∉ R → ∃ l ∈ L, ∃ j ∈ S l, j ∈ F i l) ∧
        k * (∑ i ∈ R, ∑ l ∈ L, (F i l).card) ≤ Ω * (I.card - R.card) := by
  induction L using Finset.induction_on with
  | empty =>
      refine ⟨fun _ => ∅, by simp, I, Finset.Subset.rfl, ?_, by simp⟩
      exact fun i hi hn => (hn hi).elim
  | @insert l L hl ih =>
      have hmem : ∀ m ∈ L, m ∈ insert l L := fun m hm => Finset.mem_insert_of_mem hm
      obtain ⟨S, hS, J, hJI, hhit, hJbound⟩ :=
        ih (fun i hi m hm => hF i hi m (hmem m hm)) (fun m hm => hΩ m (hmem m hm))
      obtain ⟨A, hAX, hAk, R, hRJ, hnew, hRbound⟩ :=
        lngC_part_pick J (X l) (fun i => F i l)
          (fun i hi => hF i (hJI hi) l (Finset.mem_insert_self _ _)) k
      let S' := Function.update S l A
      refine ⟨S', ?_, R, hRJ.trans hJI, ?_, ?_⟩
      · intro m hm
        rcases Finset.mem_insert.mp hm with rfl | hm
        · simpa only [S', Function.update_self] using And.intro hAX hAk
        · have hml : m ≠ l := fun he => hl (he ▸ hm)
          simpa only [S', Function.update_of_ne hml] using hS m hm
      · intro i hi hni
        by_cases hij : i ∈ J
        · obtain ⟨x, hx, hxi⟩ := hnew i hij hni
          exact ⟨l, Finset.mem_insert_self _ _, x, by simpa only [S', Function.update_self] using hx, hxi⟩
        · obtain ⟨m, hm, x, hx, hxi⟩ := hhit i hi hij
          have hml : m ≠ l := fun he => hl (he ▸ hm)
          exact ⟨m, hmem m hm, x, by simpa only [S', Function.update_of_ne hml] using hx, hxi⟩
      · have hmono : (∑ i ∈ R, ∑ m ∈ L, (F i m).card) ≤ ∑ i ∈ J, ∑ m ∈ L, (F i m).card :=
          Finset.sum_le_sum_of_subset_of_nonneg hRJ (fun _ _ _ => Nat.zero_le _)
        have hold := (Nat.mul_le_mul_left k hmono).trans hJbound
        have hnew' := hRbound.trans (Nat.mul_le_mul_right (J.card - R.card) (hΩ l (Finset.mem_insert_self _ _)))
        have hsplit : I.card - R.card = (J.card - R.card) + (I.card - J.card) := by
          have := Finset.card_le_card hRJ
          have := Finset.card_le_card hJI
          omega
        simp only [Finset.sum_insert hl, Finset.sum_add_distrib, Nat.mul_add, hsplit]
        exact add_le_add hnew' hold

end ChaosF.Proofs
