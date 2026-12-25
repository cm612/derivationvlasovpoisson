module

public import ChaosF.Section9.Proofs.LngATuple

/-! # Part F, Section 9: covering launch tuples by a disjoint family -/

@[expose] public section

namespace ChaosF.Proofs

open Set Classical

lemma lngA_launch_pack {N d : ℕ} (A : Set (Fin (d + 1) → Phase)) (Z : Config N) :
    ∃ F : Finset (Fin (d + 1) ↪ Fin N),
      (∀ e ∈ F, (fun j => Z (e j)) ∈ A) ∧
      (∀ e ∈ F, ∀ e' ∈ F, e ≠ e' → ∀ j j', e j ≠ e' j') ∧
      ∃ U : Finset (Fin N), U.card ≤ F.card * (d + 1) ∧
        ∀ e : Fin (d + 1) ↪ Fin N, (fun j => Z (e j)) ∈ A → ∃ j, e j ∈ U := by
  let P : Finset (Finset (Fin (d + 1) ↪ Fin N)) := Finset.univ.filter fun F =>
    (∀ e ∈ F, (fun j => Z (e j)) ∈ A) ∧
      (∀ e ∈ F, ∀ e' ∈ F, e ≠ e' → ∀ j j', e j ≠ e' j')
  obtain ⟨F, hF, hmax⟩ := Finset.exists_max_image P Finset.card ⟨∅, by simp [P]⟩
  obtain ⟨hqual, hdis⟩ := (Finset.mem_filter.mp hF).2
  let support (e : Fin (d + 1) ↪ Fin N) := Finset.univ.image e
  let U := F.biUnion support
  have hmem (e : Fin (d + 1) ↪ Fin N) (he : e ∈ F) (j : Fin (d + 1)) : e j ∈ U :=
    Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
  refine ⟨F, hqual, hdis, U, ?_, ?_⟩
  · calc
      _ ≤ ∑ e ∈ F, (support e).card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ F, (d + 1) := by
        refine Finset.sum_le_sum fun e _ => ?_
        exact Finset.card_image_le.trans_eq (by rw [Finset.card_univ, Fintype.card_fin])
      _ = _ := by rw [Finset.sum_const, Nat.nsmul_eq_mul]
  intro e he
  by_contra hnone
  have hnot : e ∉ F := fun heF => hnone ⟨0, hmem e heF 0⟩
  have hnew (q : Fin (d + 1) ↪ Fin N) (hq : q ∈ F) (j j' : Fin (d + 1)) : e j ≠ q j' := by
    intro heq
    exact hnone ⟨j, heq.symm ▸ hmem q hq j'⟩
  have hins : insert e F ∈ P := by
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hpF
      · exact he
      · exact hqual p hpF
    · intro p hp q hq hne j j'
      rcases Finset.mem_insert.mp hp with hpe | hpF
      · subst p
        rcases Finset.mem_insert.mp hq with hqe | hqF
        · exact (hne hqe.symm).elim
        · exact hnew q hqF j j'
      · rcases Finset.mem_insert.mp hq with hqe | hqF
        · subst q
          exact (hnew p hpF j' j).symm
        · exact hdis p hpF q hqF hne j j'
  have hle := hmax (insert e F) hins
  rw [Finset.card_insert_of_notMem hnot] at hle
  omega

end ChaosF.Proofs
