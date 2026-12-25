module

public import ChaosF.Section9.Proofs.LngBMembers
public import ChaosF.Section9.Proofs.LngALocal

/-! # Part F, Section 9: splitting the exterior impulse before and after entry (L10168–10187) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries)
open S9 Set Classical

private lemma lngB_ext_force_nonneg {N : ℕ} (D : Block N) (u : ℝ) (i j : Fin N) :
    0 ≤ D.F u i j := by
  unfold Block.F Sparse.pairF charge
  positivity

lemma lngB_entry_of_not_mem_cur {N : ℕ} (D : Block N) (H : Entries N) {u : ℝ}
    (hu : u ∈ Icc 0 D.tf) {i : Fin N} (hi : i ∉ cur D H u) :
    u < entry D H i :=
  lt_of_not_ge fun he => hi ((lngB_mem_cur D H i hu).2 he)

theorem lngB_ext_split {N : ℕ} (D : Block N) (H : Entries N) (hH : IsHistory D H)
    (ho : Closed D D.O) {n : ℕ} {t u : ℝ} (ht : Current D H n t) (hu₀ : 0 ≤ u) (hu : u < t) :
    let U := before D H n
    let B := cur D H u
    (∑ i ∈ U, ∑ j ∈ Finset.univ.filter (fun j => j ∉ U), D.F u i j) ≤
      (∑ i ∈ B, ∑ j ∈ Finset.univ.filter (fun j => j ∉ B), D.F u i j) +
        ∑ i ∈ U, if u < entry D H i then
          ∑ j ∈ Finset.univ.filter (fun j => j ∉ grp D i), D.F u i j else 0 := by
  intro U B
  let row := fun i => ∑ j ∈ Finset.univ.filter (fun j => j ∉ U), D.F u i j
  let pre := fun i => if u < entry D H i then
    ∑ j ∈ Finset.univ.filter (fun j => j ∉ grp D i), D.F u i j else 0
  have hBU : B ⊆ U := lngB_cur_subset D H hH ht hu
  have hdom : U.filter (fun i => i ∈ B) = B := Finset.filter_mem_eq_of_subset hBU
  have hUc : Closed D U := lngA_before_closed D H ho n
  have hu' : u ∈ Icc 0 D.tf := ⟨hu₀, hu.le.trans ht.2.2.1⟩
  have hsplit := Finset.sum_filter_add_sum_filter_not U (fun i => i ∈ B) row
  rw [hdom] at hsplit
  change (∑ i ∈ U, row i) ≤ (∑ i ∈ B, ∑ j ∈ Finset.univ.filter (fun j => j ∉ B), D.F u i j) +
    ∑ i ∈ U, pre i
  rw [← hsplit]
  apply add_le_add
  · refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun j _ _ => lngB_ext_force_nonneg D u i j)
    intro j hj
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hjB => (Finset.mem_filter.1 hj).2 (hBU hjB)⟩
  · calc
      _ ≤ ∑ i ∈ U.filter (fun i => i ∉ B), pre i := by
        refine Finset.sum_le_sum fun i hi => ?_
        obtain ⟨hiU, hiB⟩ := Finset.mem_filter.1 hi
        change row i ≤ if u < entry D H i then
          ∑ j ∈ Finset.univ.filter (fun j => j ∉ grp D i), D.F u i j else 0
        rw [ite_eq_left (lngB_entry_of_not_mem_cur D H hu' hiB)]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => lngB_ext_force_nonneg D u i j)
        intro j hj
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hjg =>
          (Finset.mem_filter.1 hj).2 (hUc i hiU hjg)⟩
      _ ≤ ∑ i ∈ U, pre i := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => ?_)
        dsimp only [pre]
        split
        · exact Finset.sum_nonneg fun j _ => lngB_ext_force_nonneg D u i j
        · exact le_rfl

#print axioms lngB_ext_split

end ChaosF.Proofs
