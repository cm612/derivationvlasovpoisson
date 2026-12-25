module

public import ChaosF.MathlibImports

@[expose] public section
namespace ChaosF.S7

/-- Combine the small placement cuts from different dyadic tests.
The total ignored weight is at most the sum of their costs, and every
retained test bound still holds on the common remainder. -/
theorem signed_trim_union {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (I : Finset ι) (cut test : ι → Finset α) (π : α → ℝ) (hπ : ∀ x, 0 ≤ π x)
    (B T : ι → ℝ)
    (hcut : ∀ i∈I, ∑ x∈cut i, π x ≤ B i)
    (htest : ∀ i∈I, ∑ x∈test i \ cut i, π x ≤ T i) :
    let U := I.biUnion cut
    (∑ x∈U, π x) ≤ ∑ i∈I, B i ∧
      ∀ i∈I, ∑ x∈test i \ U, π x ≤ T i := by
  classical
  let U := I.biUnion cut
  have hsum : (∑ x∈U, π x) ≤ ∑ i∈I, ∑ x∈cut i, π x := by
    unfold U
    induction I using Finset.induction_on with
    | empty => simp
    | insert i J hi ih =>
      have he : (insert i J).biUnion cut = cut i ∪ J.biUnion cut := by
        ext x
        simp only [Finset.mem_biUnion,Finset.mem_insert,Finset.mem_union]
        constructor
        · rintro ⟨j,(rfl|hj),hx⟩
          · exact Or.inl hx
          · exact Or.inr ⟨j,hj,hx⟩
        · rintro (hx|⟨j,hj,hx⟩)
          · exact ⟨i,Or.inl rfl,hx⟩
          · exact ⟨j,Or.inr hj,hx⟩
      rw [he,Finset.sum_insert hi]
      have hd : Disjoint (cut i \ J.biUnion cut) (J.biUnion cut) :=
        Finset.disjoint_left.mpr fun x hx hy => (Finset.mem_sdiff.mp hx).2 hy
      rw [←Finset.sdiff_union_self_eq_union,Finset.sum_union hd]
      exact add_le_add
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun x _ _ => hπ x)
        (ih (fun j hj => hcut j (Finset.mem_insert_of_mem hj))
          (fun j hj => htest j (Finset.mem_insert_of_mem hj)))
  refine ⟨hsum.trans (Finset.sum_le_sum hcut),?_⟩
  intro i hi
  have hc : cut i ⊆ U := fun x hx => Finset.mem_biUnion.mpr ⟨i,hi,hx⟩
  have hs : test i \ U ⊆ test i \ cut i := fun x hx => Finset.mem_sdiff.mpr
    ⟨(Finset.mem_sdiff.mp hx).1,fun hx' => (Finset.mem_sdiff.mp hx).2 (hc hx')⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hs (fun x _ _ => hπ x)).trans (htest i hi)

end ChaosF.S7
