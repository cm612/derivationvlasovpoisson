module

public import ChaosF.Section9.Proofs.LngCPartSample

/-! # Selecting two separated hits for every target -/

@[expose] public section

namespace ChaosF.Proofs

theorem lngC_part_twice {ι α : Type} [DecidableEq α] (I : Finset ι) (L : Finset ℕ)
    (X : ℕ → Finset α) (F : ι → ℕ → Finset α)
    (hF : ∀ i ∈ I, ∀ l ∈ L, F i l ⊆ X l) (k Ω m : ℕ) (hΩ : ∀ l ∈ L, (X l).card ≤ Ω)
    (hpos : 0 < Ω) (hm : I.card < 2^m) (t : ι → ℕ → α → ℝ) (δ : ℝ)
    (hh : ∀ i ∈ I, ∀ u : ℝ, Ω ≤ k * (∑ l ∈ L, ((F i l).filter fun j => δ ≤ |u-t i l j|).card)) :
    ∃ S : ℕ → Finset α, (∀ l ∈ L, S l ⊆ X l ∧ (S l).card ≤ 2*m*k) ∧
      ∀ i ∈ I, ∃ l ∈ L, ∃ j ∈ S l, j ∈ F i l ∧
        ∃ l' ∈ L, ∃ j' ∈ S l', j' ∈ F i l' ∧ δ ≤ |t i l j-t i l' j'| := by
  classical
  have hfirst (i : ι) (hi : i ∈ I) : Ω ≤ k * (∑ l ∈ L, (F i l).card) :=
    (hh i hi 0).trans (Nat.mul_le_mul_left k
      (Finset.sum_le_sum fun l _ => Finset.card_le_card (Finset.filter_subset _ _)))
  obtain ⟨S, hS, hs⟩ := lngC_part_sample I L X F hF k Ω m hΩ hpos hfirst hm
  have hclock (i : ι) (hi : i ∈ I) : ∃ u : ℝ, ∃ l ∈ L, ∃ j ∈ S l, j ∈ F i l ∧ u = t i l j := by
    obtain ⟨l, hl, j, hj, hji⟩ := hs i hi
    exact ⟨t i l j, l, hl, j, hj, hji, rfl⟩
  let u (i : ι) := if hi : i ∈ I then (hclock i hi).choose else 0
  have htime (i : ι) (hi : i ∈ I) : ∃ l ∈ L, ∃ j ∈ S l, j ∈ F i l ∧ u i = t i l j := by
    simpa only [u, dif_pos hi] using (hclock i hi).choose_spec
  let G (i : ι) (l : ℕ) := (F i l).filter fun j => δ ≤ |u i - t i l j|
  have hG (i : ι) (hi : i ∈ I) (l : ℕ) (hl : l ∈ L) : G i l ⊆ X l :=
    (Finset.filter_subset _ _).trans (hF i hi l hl)
  obtain ⟨V, hV, hv⟩ := lngC_part_sample I L X G hG k Ω m hΩ hpos (fun i hi => hh i hi (u i)) hm
  refine ⟨fun l => S l ∪ V l, ?_, ?_⟩
  · intro l hl
    refine ⟨Finset.union_subset (hS l hl).1 (hV l hl).1, ?_⟩
    calc
      _ ≤ (S l).card + (V l).card := Finset.card_union_le _ _
      _ ≤ m*k + m*k := add_le_add (hS l hl).2 (hV l hl).2
      _ = 2*m*k := by ring
  · intro i hi
    obtain ⟨l, hl, j, hj, hji, hu⟩ := htime i hi
    obtain ⟨l', hl', j', hj', hg⟩ := hv i hi
    have hgj := Finset.mem_filter.mp hg
    exact ⟨l, hl, j, Finset.mem_union_left _ hj, hji,
      l', hl', j', Finset.mem_union_right _ hj', hgj.1, hu ▸ hgj.2⟩

end ChaosF.Proofs
