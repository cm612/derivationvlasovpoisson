module
public import ChaosF.Section4.Proofs.ContactBlockPartition
public import ChaosF.Section4.Proofs.ContactSelectBlockMarks
public import ChaosF.Section4.Proofs.ContactNarrowTests
public import ChaosF.Section4.Proofs.ContactBlockCatalogue

@[expose] public section
namespace ChaosF.Proofs
open Set Classical S4
set_option backward.isDefEq.respectTransparency false

/-- Assemble selected step/label pairs and count the discarded launch
labels directly, without identifying labels across different steps. -/
theorem contact_block_collection {N : ℕ} (hN : 1≤N) (J : Finset ℕ)
    (I : ℕ→Step N) (Z : ℝ → Config N) (Del : ℕ→Finset (Fin N))
    (hab : ∀ j∈J,(I j).a≤(I j).b) (hd : ∀ j∈J,(I j).d=scd N)
    (hpos : ∀ j∈J,∀ i,i∉(I j).J→∀ u∈Icc (I j).a (I j).b,
      ‖(Z u i).1-((Z (I j).a i).1+(u-(I j).a)•(Z (I j).a i).2)‖ ≤ scd N/8) :
    ∃ S : Finset (ℕ×Fin N),∃ τ : ℕ×Fin N→ℝ,∃ partner : ℕ×Fin N→Fin N,
      S.card≤J.card*N ∧
      (∑ j∈J,((contactSeeds (I j) Z).card:ℝ))≤(S.card:ℝ)+
        (∑ j∈J,((Del j).card:ℝ))+(∑ j∈J,((regularFast (Z (I j).a)).card:ℝ)) ∧
      ∀ k∈S,k.1∈J ∧ k.2∉Del k.1 ∧ ‖(Z (I k.1).a k.2).2‖≤logScale N^2 ∧
        τ k∈Icc 0 ((I k.1).b-(I k.1).a) ∧ partner k∈(I k.1).J ∧
        ‖(Z ((I k.1).a+τ k) (partner k)).1-((Z (I k.1).a k.2).1+τ k•(Z (I k.1).a k.2).2)‖≤3*rc' N := by
  classical
  have he (j : ℕ) (hj : j∈J) := contact_select_block_marks hN (I j) Z (Del j) (hab j hj) (hd j hj) (hpos j hj)
  choose Sj τj pj hc hct using he
  let A := fun j=>if hj:j∈J then Sj j hj else ∅
  let S := J.biUnion (fun j=>(A j).image (Prod.mk j))
  let τ := fun k : ℕ×Fin N=>if hj:k.1∈J then τj k.1 hj k.2 else 0
  let p := fun k : ℕ×Fin N=>if hj:k.1∈J then pj k.1 hj k.2 else k.2
  have hcard := contact_step_pairs_card J A
  have hcard' : S.card≤J.card*N := by
    rw [show S.card=∑ j∈J,(A j).card from hcard]
    calc
      _ ≤ ∑ _j∈J,N := Finset.sum_le_sum fun j _=>(A j).card_le_univ.trans_eq (Fintype.card_fin N)
      _ = _ := by simp
  refine ⟨S,τ,p,hcard',?_,?_⟩
  · have hcardreal : (S.card:ℝ)=∑ j∈J,((A j).card:ℝ) := by exact_mod_cast hcard
    rw [hcardreal]
    calc
      _ ≤ ∑ j∈J,(((A j).card:ℝ)+(Del j).card+(regularFast (Z (I j).a)).card) := by
        apply Finset.sum_le_sum
        intro j hj
        unfold A; rw [dif_pos hj]
        exact_mod_cast hc j hj
      _ = _ := by simp [Finset.sum_add_distrib]
  · intro k hk
    obtain ⟨j,hj,hi⟩ := Finset.mem_biUnion.mp hk
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hi
    have hi' : i∈Sj j hj := by simpa [A,hj] using hi
    have hh := hct j hj i hi'
    refine ⟨hj,?_⟩
    simpa [τ,p,hj] using hh

end ChaosF.Proofs
