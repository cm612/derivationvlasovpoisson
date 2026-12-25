module
public import ChaosF.Section7.Proofs.W1NearFibre

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical

variable {V : Type*} [DecidableEq V]

/-- A restricted middle relation has small forward incidence if each
possible endpoint occurs in an observed past pair, and small backward
incidence if each possible source occurs in a fine pair. No degree
bound for the full derivative graph is needed. -/
theorem w1_near_middle_degree (A S : Finset V) (R Q H : V→V→Prop) (D : ℕ)
    (hS : S⊆A)
    (hF : ∀ i∈S,(((S ×ˢ A).filter fun e=>H i e.1 ∧ Q e.1 e.2).card)≤D)
    (hP : ∀ k∈S,(((S ×ˢ S).filter fun e=>H e.1 k ∧ R e.1 e.2).card)≤D) :
    let M := fun i k=>i∈S ∧ k∈S ∧ H i k ∧ (∃ j∈S,R i j) ∧ (∃ l∈A,Q k l)
    (∀ i,(mkt_nf M A i).card≤D) ∧ (∀ k,(mkt_nb M A k).card≤D) := by
  intro M
  classical
  constructor
  · intro i
    by_cases hi : i∈S
    · let U := (S ×ˢ A).filter fun e=>H i e.1 ∧ Q e.1 e.2
      have hinc : mkt_nf M A i⊆U.image Prod.fst := by
        intro k hk
        obtain ⟨_,_,hkS,hH,_,l,hl,hQ⟩ := mkt_mem_nf.mp hk
        exact mem_image.mpr ⟨(k,l),mem_filter.mpr ⟨mem_product.mpr ⟨hkS,hl⟩,hH,hQ⟩,rfl⟩
      exact (card_le_card hinc).trans (card_image_le.trans (hF i hi))
    · have he : mkt_nf M A i=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro k hk
        exact hi (mkt_mem_nf.mp hk).2.1
      simp [he]
  · intro k
    by_cases hk : k∈S
    · let U := (S ×ˢ S).filter fun e=>H e.1 k ∧ R e.1 e.2
      have hinc : mkt_nb M A k⊆U.image Prod.fst := by
        intro i hi
        obtain ⟨_,hiS,_,hH,⟨j,hj,hR⟩,_⟩ := mkt_mem_nb.mp hi
        exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨hiS,hj⟩,hH,hR⟩,rfl⟩
      exact (card_le_card hinc).trans (card_image_le.trans (hP k hk))
    · have he : mkt_nb M A k=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro i hi
        exact hk (mkt_mem_nb.mp hi).2.2.1
      simp [he]

/-- Shared receiver: both directions of the ordinary row are bounded
by symmetry without restricting to participants. -/
theorem w1_near_ordinary_degree (A S : Finset V) (H : V→V→Prop)
    (hsymm : ∀ i k,H i k→H k i) (D : ℕ)
    (hD : ∀ i∈S,(S.filter (H i)).card≤D) :
    let M := fun i k=>i∈S ∧ k∈S ∧ H i k
    (∀ i,(mkt_nf M A i).card≤D) ∧ (∀ k,(mkt_nb M A k).card≤D) := by
  intro M
  classical
  constructor
  · intro i
    by_cases hi : i∈S
    · exact (card_le_card (show mkt_nf M A i⊆S.filter (H i) from
        fun k hk=>mem_filter.mpr ⟨(mkt_mem_nf.mp hk).2.2.1,(mkt_mem_nf.mp hk).2.2.2⟩)).trans (hD i hi)
    · have he : mkt_nf M A i=∅ := eq_empty_iff_forall_notMem.mpr
        (fun k hk=>hi (mkt_mem_nf.mp hk).2.1)
      simp [he]
  · intro k
    by_cases hk : k∈S
    · exact (card_le_card (show mkt_nb M A k⊆S.filter (H k) from
        fun i hi=>mem_filter.mpr ⟨(mkt_mem_nb.mp hi).2.1,hsymm i k (mkt_mem_nb.mp hi).2.2.2⟩)).trans (hD k hk)
    · have he : mkt_nb M A k=∅ := eq_empty_iff_forall_notMem.mpr
        (fun i hi=>hk (mkt_mem_nb.mp hi).2.2.1)
      simp [he]

end ChaosF.Proofs
