module

public import RieszChaos.ProofsB.Cut.TripleCount

@[expose] public section
namespace RieszChaos.ProofsB
open Finset

theorem cut_triple_label_range {N : ℕ} (p : CutTripleIndex N × CutTripleIndex N) :
    cut_six_count p ∈ Icc 3 6 := by
  have h : ({p.1.i,p.1.j,p.1.k} : Finset (Fin N)) ⊆ univ.image (cut_six_slots p) := by
    intro l hl
    simp only [mem_insert, mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact mem_image.mpr ⟨0,mem_univ _,rfl⟩
    · exact mem_image.mpr ⟨1,mem_univ _,rfl⟩
    · exact mem_image.mpr ⟨2,mem_univ _,rfl⟩
  obtain ⟨hi,hj⟩ := mem_predictionIndexSet.mp p.1.hk
  refine mem_Icc.mpr ⟨?_, card_image_le.trans (by simp)⟩
  simpa [cut_six_count, p.1.hij, hi.symm, hj.symm] using card_le_card h

theorem cut_triple_label_six {N : ℕ} {a b : CutTripleIndex N}
    (h : cut_six_count (a,b) = 6) : cut_triple_disjoint a b := by
  have hinj : Function.Injective (cut_six_slots (a,b)) := by
    have H := card_image_iff.mp (show (univ.image (cut_six_slots (a,b))).card =
        (univ : Finset (Fin 6)).card from h.trans (by simp))
    exact fun _ _ he => H (mem_univ _) (mem_univ _) he
  have hn (i j : Fin 6) (hne : i ≠ j) := hinj.ne hne
  simp only [cut_triple_disjoint, disjoint_insert_left, disjoint_singleton_left,
    mem_insert, mem_singleton, not_or]
  exact ⟨⟨hn 0 3 (by decide),hn 0 4 (by decide),hn 0 5 (by decide)⟩,
    ⟨hn 1 3 (by decide),hn 1 4 (by decide),hn 1 5 (by decide)⟩,
    hn 2 3 (by decide),hn 2 4 (by decide),hn 2 5 (by decide)⟩

end RieszChaos.ProofsB
