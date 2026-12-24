module

public import ChaosF.Section6.PredDefs

/-! # Trimming of tuples (`S7.tuple_trim`)

Take a maximal pairwise disjoint subfamily `𝒟 ⊆ 𝒯`. Its labels form `O`, which has at most `n K` elements and meets every tuple
(by maximality, a tuple outside `𝒟` shares a label with a member of `𝒟`). Double counting over `O` gives the degree bound.
-/

@[expose] public section

namespace ChaosF.Proofs

open Classical

/-- Pairwise disjointness of a family of `n`-tuples: distinct members share no label. -/
def tt_Disj {V : Type*} {n : ℕ} (𝒟 : Finset (Fin n → V)) : Prop :=
  ∀ τ ∈ 𝒟, ∀ τ' ∈ 𝒟, τ ≠ τ' → ∀ i j, τ i ≠ τ' j

/-- **Trimming** (`S7.tuple_trim`). -/
theorem tuple_trim_proof {V : Type*} [Fintype V] (n K : ℕ) (𝒯 : Finset (Fin n → V)) (hn : 1 ≤ n) (hK : ∀ 𝒟 ⊆ 𝒯, (∀ τ ∈ 𝒟, ∀ τ' ∈ 𝒟, τ ≠ τ' → ∀ i j, τ i ≠ τ' j) → 𝒟.card ≤ K) :
    (∃ O : Finset V, O.card ≤ n * K ∧ ∀ τ ∈ 𝒯, ∃ i, τ i ∈ O) ∧ ∀ D : ℕ, (∀ v, (𝒯.filter fun τ => ∃ i, τ i = v).card ≤ D) → 𝒯.card ≤ n * K * D := by
  -- a maximal disjoint subfamily
  set 𝒮 : Finset (Finset (Fin n → V)) := 𝒯.powerset.filter fun 𝒟 => tt_Disj 𝒟 with h𝒮
  have hne : 𝒮.Nonempty := ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, fun τ hτ => by simp at hτ⟩⟩
  obtain ⟨𝒟, h𝒟mem, hmax⟩ := Finset.exists_max_image 𝒮 Finset.card hne
  have h𝒟 : 𝒟 ⊆ 𝒯 ∧ tt_Disj 𝒟 := by
    simpa [h𝒮] using h𝒟mem
  obtain ⟨h𝒟sub, h𝒟dis⟩ := h𝒟
  have hcard : 𝒟.card ≤ K := hK 𝒟 h𝒟sub h𝒟dis
  -- the labels of the maximal subfamily
  set O : Finset V := 𝒟.biUnion fun τ => Finset.univ.image τ with hO
  have hOcard : O.card ≤ n * K := by
    calc O.card ≤ ∑ τ ∈ 𝒟, (Finset.univ.image τ).card := Finset.card_biUnion_le
      _ ≤ ∑ _τ ∈ 𝒟, n := Finset.sum_le_sum fun τ _ => by
          calc (Finset.univ.image τ).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
            _ = n := by simp
      _ = 𝒟.card * n := by simp
      _ ≤ K * n := Nat.mul_le_mul_right n hcard
      _ = n * K := Nat.mul_comm K n
  have hcover : ∀ τ ∈ 𝒯, ∃ i, τ i ∈ O := by
    intro τ hτ
    by_cases hτ𝒟 : τ ∈ 𝒟
    · exact ⟨⟨0, by omega⟩, by
        rw [hO, Finset.mem_biUnion]
        exact ⟨τ, hτ𝒟, by simp⟩⟩
    · -- otherwise `insert τ 𝒟` is not disjoint, by maximality
      have hnot : ¬ tt_Disj (insert τ 𝒟) := by
        intro hd
        have hmem : insert τ 𝒟 ∈ 𝒮 := by
          simp only [h𝒮, Finset.mem_filter, Finset.mem_powerset]
          exact ⟨Finset.insert_subset hτ h𝒟sub, hd⟩
        have hlt : 𝒟.card < (insert τ 𝒟).card := Finset.card_lt_card (Finset.ssubset_insert hτ𝒟)
        have := hmax (insert τ 𝒟) hmem
        omega
      unfold tt_Disj at hnot
      push_neg at hnot
      obtain ⟨a, ha, b, hb, hab, i, j, hij⟩ := hnot
      rw [Finset.mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact absurd rfl hab
      · -- a = τ, b ∈ 𝒟, hij : τ i = b j
        exact ⟨i, by
          rw [hO, Finset.mem_biUnion]
          exact ⟨b, hb, Finset.mem_image.2 ⟨j, Finset.mem_univ _, hij.symm⟩⟩⟩
      · -- a ∈ 𝒟, b = τ, hij : a i = τ j
        exact ⟨j, by
          rw [hO, Finset.mem_biUnion]
          exact ⟨a, ha, Finset.mem_image.2 ⟨i, Finset.mem_univ _, hij⟩⟩⟩
      · exact absurd hij (h𝒟dis a ha b hb hab i j)
  refine ⟨⟨O, hOcard, hcover⟩, ?_⟩
  intro D hD
  -- double counting: each tuple contains a label of `O`
  have hsub : 𝒯 ⊆ O.biUnion fun v => 𝒯.filter fun τ => ∃ i, τ i = v := by
    intro τ hτ
    obtain ⟨i, hi⟩ := hcover τ hτ
    rw [Finset.mem_biUnion]
    exact ⟨τ i, hi, by simp [Finset.mem_filter, hτ]⟩
  calc 𝒯.card ≤ (O.biUnion fun v => 𝒯.filter fun τ => ∃ i, τ i = v).card := Finset.card_le_card hsub
    _ ≤ ∑ v ∈ O, (𝒯.filter fun τ => ∃ i, τ i = v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ O, D := Finset.sum_le_sum fun v _ => hD v
    _ = O.card * D := by simp
    _ ≤ (n * K) * D := Nat.mul_le_mul_right D hOcard

end ChaosF.Proofs
