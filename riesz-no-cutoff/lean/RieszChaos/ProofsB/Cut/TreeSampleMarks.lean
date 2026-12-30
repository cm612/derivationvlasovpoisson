module

public import RieszChaos.ProofsB.Cut.TreeBlockCode

@[expose] public section
namespace RieszChaos.ProofsB
open Finset

theorem cut_tree_block_code_mem {N : ℕ} (a : CutTreeBlock N) (x : Fin N) :
    x ∈ cut_tree_block_marks a ↔ ∃ t, cut_tree_block_code a t = x := by
  constructor
  · intro hx
    have hh : x = a.i ∨ x = a.j ∨ x = a.k.getD a.i := by
      cases h : a.k <;> simp [cut_tree_block_marks,h] at hx ⊢ <;> tauto
    rcases hh with h|h|h
    · exact ⟨0,h.symm⟩
    · exact ⟨1,h.symm⟩
    · exact ⟨2,h.symm⟩
  · rintro ⟨t,rfl⟩
    fin_cases t <;> cases h : a.k <;> simp [cut_tree_block_marks,cut_tree_block_code,h]

/-- The encoding contains exactly the union of the block marks when the
incident witness is valid. -/
theorem cut_tree_sample_marks {N r : ℕ} {ι : Type*} (A : ι ↪ CutTreeBlock N)
    (hA : ∀ a b, (A a).k.isSome = (A b).k.isSome) (f : Fin r → (Fin N × ι × ι))
    (hf : ∀ t, (f t).1 ∈ cut_tree_block_marks (A (f t).2.1) ∧
      (f t).1 ∈ cut_tree_block_marks (A (f t).2.2)) (x : Fin N) :
    x ∈ Finset.univ.image (cut_tree_incident_code A hA f) ↔
      ∃ t : Fin r × Bool, x ∈ cut_tree_block_marks
        (A (if t.2 then (f t.1).2.1 else (f t.1).2.2)) := by
  constructor
  · rintro hx
    obtain ⟨⟨t,tag⟩,_,rfl⟩ := Finset.mem_image.mp hx
    cases tag with
    | inl u => exact ⟨(t,true),(hf t).1⟩
    | inr a => exact ⟨(t,a.1),(cut_tree_block_code_mem _ _).2 ⟨a.2,rfl⟩⟩
  · rintro ⟨t,ht⟩
    obtain ⟨k,hk⟩ := (cut_tree_block_code_mem _ _).1 ht
    exact Finset.mem_image.mpr ⟨(t.1,Sum.inr (t.2,k)),Finset.mem_univ _,hk⟩

end RieszChaos.ProofsB
