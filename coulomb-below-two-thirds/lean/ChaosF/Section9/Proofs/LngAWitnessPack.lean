module

public import ChaosF.Section9.Proofs.LngALaunchPack

/-! # Covering labels by supports of a maximal disjoint witness family -/

@[expose] public section

namespace ChaosF.Proofs

open Classical

lemma lngA_witness_pack {N w m : ℕ} (hw : 0 < w)
    (A : Finset (Fin N)) (R : (Fin w ↪ Fin N) → Prop) (S : Fin N → Finset (Fin N))
    (hc : ∀ j, (S j).card ≤ m) (hex : ∀ i ∈ A, ∃ e, R e ∧ ∀ j, i ∈ S (e j))
    (b : ℝ) (hb : ∀ F : Finset (Fin w ↪ Fin N), (∀ e ∈ F, R e) →
      (∀ e ∈ F, ∀ e' ∈ F, e ≠ e' → ∀ j j', e j ≠ e' j') → (F.card : ℝ) ≤ b) :
    (A.card : ℝ) ≤ b * (w * (m : ℝ)) := by
  let P : Finset (Finset (Fin w ↪ Fin N)) := Finset.univ.filter fun F =>
    (∀ e ∈ F, R e) ∧ (∀ e ∈ F, ∀ e' ∈ F, e ≠ e' → ∀ j j', e j ≠ e' j')
  obtain ⟨F, hF, hmax⟩ := Finset.exists_max_image P Finset.card ⟨∅, by simp [P]⟩
  obtain ⟨hqual, hdis⟩ := (Finset.mem_filter.mp hF).2
  let support (e : Fin w ↪ Fin N) := Finset.univ.biUnion fun j => S (e j)
  let U := F.biUnion support
  have hmem (e : Fin w ↪ Fin N) (he : e ∈ F) (j : Fin w) {i : Fin N}
      (hi : i ∈ S (e j)) : i ∈ U :=
    Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hi⟩⟩
  have hcover : A ⊆ U := by
    intro i hi
    obtain ⟨e, he, hS⟩ := hex i hi
    by_contra hnone
    have hnot : e ∉ F := fun heF => hnone (hmem e heF ⟨0, hw⟩ (hS ⟨0, hw⟩))
    have hnew (q : Fin w ↪ Fin N) (hq : q ∈ F) (j j' : Fin w) : e j ≠ q j' := by
      intro heq
      exact hnone (hmem q hq j' (heq ▸ hS j))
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

  have hsize (e : Fin w ↪ Fin N) : (support e).card ≤ w * m := by
    calc
      _ ≤ ∑ j : Fin w, (S (e j)).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin w, m := Finset.sum_le_sum fun j _ => hc (e j)
      _ = _ := by simp [Nat.nsmul_eq_mul]
  have hU : U.card ≤ F.card * (w * m) := by
    calc
      _ ≤ ∑ e ∈ F, (support e).card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ F, w * m := Finset.sum_le_sum fun e _ => hsize e
      _ = _ := by rw [Finset.sum_const, Nat.nsmul_eq_mul]
  have hcard : (A.card : ℝ) ≤ (F.card : ℝ) * (w * (m : ℝ)) := by
    exact_mod_cast (Finset.card_le_card hcover).trans hU
  exact hcard.trans (mul_le_mul_of_nonneg_right (hb F hqual hdis) (by positivity))

end ChaosF.Proofs
