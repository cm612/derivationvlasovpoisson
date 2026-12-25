module
public import ChaosF.Section4.Proofs.ContactComponents

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical
set_option backward.isDefEq.respectTransparency false

theorem contact_list_remove {N : ℕ} (I : Step N) (Z : ℝ → Config N) (S D : Finset (Fin N)) (m : ℕ)
    (hclosed : ∀ i∈S,I.comp Z i⊆S) (hsize : ∀ i∈S,(I.comp Z i).card≤m) :
    ∃ S' : Finset (Fin N),S'⊆S ∧ Disjoint S' D ∧ (S'ᶜ).card≤Sᶜ.card+m*D.card ∧
      ∀ i∈S',I.comp Z i⊆S' := by
  let Loss := (D∩S).biUnion (I.comp Z)
  let S' := S\Loss
  have hsub : Loss⊆S := by
    intro j hj
    obtain ⟨i,hi,hij⟩ := mem_biUnion.mp hj
    exact hclosed i (mem_inter.mp hi).2 hij
  have hLoss : Loss.card≤m*D.card := by
    calc
      _ ≤ ∑ i∈D∩S,(I.comp Z i).card := card_biUnion_le
      _ ≤ ∑ _i∈D∩S,m := sum_le_sum fun i hi=>hsize i (mem_inter.mp hi).2
      _ = m*(D∩S).card := by simp [mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card inter_subset_left)
  refine ⟨S',sdiff_subset,?_,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro i hi hD
    exact (mem_sdiff.mp hi).2 (mem_biUnion.mpr ⟨i,mem_inter.mpr ⟨hD,(mem_sdiff.mp hi).1⟩,by simp [Step.comp]⟩)
  · have he : S'ᶜ=Sᶜ∪Loss := by ext i; simp [S']; tauto
    rw [he]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left hLoss _)
  · intro i hi j hj
    have hi' := mem_sdiff.mp hi
    have hj' : (I.graph Z).Reachable i j := by simpa [Step.comp] using hj
    refine mem_sdiff.mpr ⟨hclosed i hi'.1 hj,?_⟩
    intro hL
    obtain ⟨k,hk,hkj⟩ := mem_biUnion.mp hL
    have he : (I.graph Z).Reachable k j := by simpa [Step.comp] using hkj
    exact hi'.2 (mem_biUnion.mpr ⟨k,hk,by simpa [Step.comp] using he.trans hj'.symm⟩)

end ChaosF.Proofs
