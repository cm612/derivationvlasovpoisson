module

public import RieszChaos.ProofsB.Cut.RowMoment

@[expose] public section
namespace RieszChaos.ProofsB
open Finset Function

abbrev CutRowPair (N : ℕ) := Σ i : Fin N, ↥(univ.filter (i < ·))
abbrev CutRowTriple (N : ℕ) :=
  Σ i : Fin N, Σ j : ↥(univ.filter (i < ·)), ↥(predictionIndexSet i j)

def cut_row_pairs (N : ℕ) : CutRowPair N ↪ CutTreeBlock N where
  toFun a := ⟨a.1,a.2,none,(mem_filter.mp a.2.property).2.ne,by simp⟩
  inj' := by
    rintro ⟨i,⟨j,hj⟩⟩ ⟨i',⟨j',hj'⟩⟩ h
    cases h
    rfl

def cut_row_triples (N : ℕ) (b : Bool) : CutRowTriple N ↪ CutTreeBlock N where
  toFun a :=
    let h := (mem_filter.mp a.2.1.property).2.ne
    let hk := mem_predictionIndexSet.mp a.2.2.property
    if b then ⟨a.2.1,a.1,some a.2.2,h.symm,fun _ he => Option.some.inj he ▸ hk.symm⟩
    else ⟨a.1,a.2.1,some a.2.2,h,fun _ he => Option.some.inj he ▸ hk⟩
  inj' := by
    rintro ⟨i,⟨j,hj⟩,⟨k,hk⟩⟩ ⟨i',⟨j',hj'⟩,⟨k',hk'⟩⟩ h
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h <;> cases h <;> rfl

theorem cut_row_pairs_card (N : ℕ) : cut_row_card (cut_row_pairs N) false := by
  refine ⟨fun _ => rfl,?_⟩
  let f : CutRowPair N → Fin N × Fin N := fun a => (a.1,a.2)
  have hi : Injective f := by
    rintro ⟨i,⟨j,hj⟩⟩ ⟨i',⟨j',hj'⟩⟩ h
    cases h
    rfl
  have h := Fintype.card_le_of_injective f hi
  simp only [Fintype.card_prod,Fintype.card_fin] at h
  simp only [Bool.false_eq_true,ite_false,mul_one]
  exact_mod_cast h

theorem cut_row_triples_card (N : ℕ) (b : Bool) :
    cut_row_card (cut_row_triples N b) true := by
  refine ⟨fun a => by cases b <;> rfl,?_⟩
  let f : CutRowTriple N → (Fin N × Fin N) × Fin N := fun a => ((a.1,a.2.1),a.2.2)
  have hi : Injective f := by
    rintro ⟨i,⟨j,hj⟩,⟨k,hk⟩⟩ ⟨i',⟨j',hj'⟩,⟨k',hk'⟩⟩ h
    cases h
    rfl
  have h := Fintype.card_le_of_injective f hi
  simp only [Fintype.card_prod,Fintype.card_fin] at h
  simp only [ite_true]
  exact_mod_cast h

end RieszChaos.ProofsB
