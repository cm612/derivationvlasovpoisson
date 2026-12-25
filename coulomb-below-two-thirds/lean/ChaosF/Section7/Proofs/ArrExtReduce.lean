module

public import ChaosF.Section7.Proofs.ArrExtRecover
public import ChaosF.Section7.Proofs.ArrExtPairs
public import ChaosF.Section7.Proofs.ArrExtSplit
public import ChaosF.Section7.Proofs.ArrExtCost

/-! # Passing from separated triples to ordered pairs -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical

noncomputable def arr_ext_part {N : ℕ} (S K : Finset (Fin N))
    (W : Fin N → Fin N → ℝ) (g : Fin N → Fin N → Fin N → ℝ) (i j k : Fin N) :=
  if i ∈ S ∧ j ∈ S ∧ k ∈ K then W i j * g i j k else 0

theorem arr_ext_reduce {N : ℕ} (S V K : Finset (Fin N)) (hv : V ⊆ S)
    (W : Fin N → Fin N → ℝ) (g : Fin N → Fin N → Fin N → ℝ)
    (hw : ∀ i j, 0 ≤ W i j) (hg : ∀ i j k, 0 ≤ g i j k)
    (G : Fin N → Fin N → ℝ) (hG : ∀ i j, (∑ k ∈ K, g i j k) ≤ G i j) :
    (∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j,
      arr_ext_part V K W g i j k) ≤ ∑ i ∈ V, ∑ j ∈ V.erase i, W i j * G i j := by
  have he (i) : V.erase i = (S.erase i).filter fun j => j ∈ V := by
    ext j
    simp only [Finset.mem_erase,Finset.mem_filter]
    exact ⟨fun h => ⟨⟨h.1,hv h.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  have he (i) : V.erase i = (S.erase i).filter fun j => j ∈ V := by
    ext j
    simp only [Finset.mem_erase,Finset.mem_filter]
    exact ⟨fun h => ⟨⟨h.1,hv h.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  have hf : (S.filter fun i => i ∈ V) = V := by
    ext i
    exact Finset.mem_filter.trans ⟨And.right,fun h => ⟨hv h,h⟩⟩
  simp_rw [he,Finset.sum_filter]
  conv_rhs => rw [← hf,Finset.sum_filter]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i ∈ V
  swap
  · simp [arr_ext_part,hi,hf]
  simp only [hf,ite_eq_left hi]
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : j ∈ V
  swap
  · simp [arr_ext_part,hj]
  simp only [arr_ext_part,hi,hj,true_and,ite_eq_left hj]
  rw [← Finset.sum_filter,← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hw i j)
  refine le_trans ?_ (hG i j)
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ hk => (Finset.mem_filter.mp hk).2)
    (fun _ _ _ => hg i j _)

theorem arr_ext_partition {N : ℕ} {i j k : Fin N} {c : arr_ExtColour N}
    (hm : arr_ext_match i j k c) :
    Disjoint (arr_ext_J c) (arr_ext_J (arr_ext_flip i j k c)) ∧
      arr_ext_J c ∪ arr_ext_J (arr_ext_flip i j k c) =
        ((Finset.univ.erase i).erase j).erase k := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro l hl hl'
    have h := (Finset.mem_filter.mp hl).2
    by_cases he : l ∈ ({i,j,k} : Finset (Fin N))
    · simp [hm.1 l he] at h
    have hx := (Finset.mem_filter.mp hl').2
    simp only [arr_ext_flip,ite_eq_right he,h] at hx
    contradiction
  ext l
  have hx : l ∈ ((Finset.univ.erase i).erase j).erase k ↔ l ∉ ({i,j,k} : Finset (Fin N)) := by
    simp only [Finset.mem_erase,Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton]
    tauto
  rw [hx,Finset.mem_union,arr_ext_J,arr_ext_J,Finset.mem_filter,Finset.mem_filter,and_iff_right (Finset.mem_univ _),and_iff_right (Finset.mem_univ _)]
  change (c.1 l = true ∨ (if l ∈ ({i,j,k} : Finset (Fin N)) then c.1 l else !(c.1 l)) = true) ↔ _
  by_cases he : l ∈ ({i,j,k} : Finset (Fin N))
  · rw [ite_eq_left he,hm.1 l he]; simp only [he]; simp
  rw [ite_eq_right he]
  cases h : c.1 l <;> simp only [he] <;> simp

end ChaosF.Proofs
