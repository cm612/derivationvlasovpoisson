module

public import ChaosF.Section9.Proofs.WeightedSampling

/-! # Counting retained partners outside a time window -/

@[expose] public section

namespace ChaosF.Proofs

theorem lngA_part_split {α : Type} [DecidableEq α] (L : Finset ℕ) (E X : ℕ → Finset α)
    (t : ℕ → α → ℝ) (δ R A B : ℝ) (hh : R+A+B ≤ ((L.biUnion E).card:ℝ))
    (hA : (∑ l ∈ L, ((E l \ X l).card:ℝ)) ≤ A)
    (hB : ∀ u : ℝ, ((L.biUnion (fun l => (E l).filter (fun j => |u-t l j| < δ))).card:ℝ) ≤ B) :
    ∀ u : ℝ, R ≤ ((∑ l ∈ L, ((E l ∩ X l).filter (fun j => δ ≤ |u-t l j|)).card : ℕ):ℝ) := by
  intro u
  let Outside (l : ℕ) := E l \ X l
  let Window (l : ℕ) := (E l).filter (fun j => |u-t l j| < δ)
  let Retained (l : ℕ) := (E l ∩ X l).filter (fun j => δ ≤ |u-t l j|)
  have hsub : L.biUnion E ⊆ (L.biUnion Outside ∪ L.biUnion Window) ∪ L.biUnion Retained := by
    intro j hj
    obtain ⟨l, hl, hjl⟩ := Finset.mem_biUnion.mp hj
    by_cases hx : j ∈ X l
    · by_cases ht : |u-t l j| < δ
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨l, hl, Finset.mem_filter.mpr ⟨hjl, ht⟩⟩))
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨l, hl,
          Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hjl, hx⟩, le_of_not_gt ht⟩⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨l, hl, Finset.mem_sdiff.mpr ⟨hjl, hx⟩⟩))
  have hcard : ((L.biUnion E).card : ℝ) ≤
      ((L.biUnion Outside).card : ℝ) + ((L.biUnion Window).card : ℝ) + ((L.biUnion Retained).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hout : ((L.biUnion Outside).card : ℝ) ≤ A := by
    refine le_trans ?_ hA
    exact_mod_cast (Finset.card_biUnion_le (s := L) (t := Outside))
  have hwin : ((L.biUnion Window).card : ℝ) ≤ B := hB u
  have hret : ((L.biUnion Retained).card : ℝ) ≤ ↑(∑ l ∈ L, (Retained l).card) := by
    exact_mod_cast (Finset.card_biUnion_le (s := L) (t := Retained))
  change R ≤ ↑(∑ l ∈ L, (Retained l).card)
  linarith only [hh, hcard, hout, hwin, hret]

end ChaosF.Proofs
