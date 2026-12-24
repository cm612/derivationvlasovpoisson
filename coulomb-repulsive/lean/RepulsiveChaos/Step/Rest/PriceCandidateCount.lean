module
public import RepulsiveChaos.Step.Rest.PriceCandidates

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

theorem priceIndex_card (N J : ℕ) : Fintype.card (PriceIndex N J)=N^2*J^2+N^3*J^4+N^4*J^4 := by
  simp only [PriceIndex,SinglePriceIndex,SharedPriceIndex,DisjointPriceIndex,PriceBin,
    Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  ring

/-- Label support contained in a fixed finite list, so the number of
candidate tuples has polynomial dependence on that list, not on N. -/
theorem price_candidate_count {N J : ℕ} (S : Finset (Fin N)) (A : Finset (PriceIndex N J))
    (h : ∀ a∈A,priceSupport a⊆S) :
    A.card≤S.card^2*J^2+S.card^3*J^4+S.card^4*J^4 := by
  let e := S.equivFin
  let code : ↥A → PriceIndex S.card J := fun a =>
    match ha : a.val with
    | .inl (i,j,b) => .inl (e ⟨i,h a.val a.property (ha ▸ (by simp [priceSupport]))⟩,
        e ⟨j,h a.val a.property (ha ▸ (by simp [priceSupport]))⟩,b)
    | .inr (.inl (i,j,k,b,c)) => .inr (.inl
        (e ⟨i,h a.val a.property (ha ▸ (by simp [priceSupport]))⟩,
         e ⟨j,h a.val a.property (ha ▸ (by simp [priceSupport]))⟩,
         e ⟨k,h a.val a.property (ha ▸ (by simp [priceSupport]))⟩,b,c))
    | .inr (.inr (i,j,k,l,b,c)) => .inr (.inr
        (e ⟨i,h a.val a.property (ha ▸ (by simp [priceSupport]))⟩,
         e ⟨j,h a.val a.property (ha ▸ (by simp [priceSupport]))⟩,
         e ⟨k,h a.val a.property (ha ▸ (by simp [priceSupport]))⟩,
         e ⟨l,h a.val a.property (ha ▸ (by simp [priceSupport]))⟩,b,c))
  let decode : PriceIndex S.card J → PriceIndex N J
    | .inl (i,j,b) => .inl ((e.symm i).val,(e.symm j).val,b)
    | .inr (.inl (i,j,k,b,c)) => .inr (.inl ((e.symm i).val,(e.symm j).val,(e.symm k).val,b,c))
    | .inr (.inr (i,j,k,l,b,c)) => .inr (.inr ((e.symm i).val,(e.symm j).val,(e.symm k).val,(e.symm l).val,b,c))
  have hdec (a : ↥A) : decode (code a)=a.val := by
    rcases a with ⟨a,ha⟩
    rcases a with ⟨i,j,b⟩|⟨i,j,k,b,c⟩|⟨i,j,k,l,b,c⟩ <;> simp [code,decode]
  have hinj : Function.Injective code := by
    intro a b hh
    exact Subtype.ext ((hdec a).symm.trans (by rw [hh,hdec b]))
  have hh := Fintype.card_le_of_injective code hinj
  rw [priceIndex_card,Fintype.card_coe] at hh
  exact hh

end RepulsiveChaos.StepRest
