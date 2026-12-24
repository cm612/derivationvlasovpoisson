module
public import ChaosF.MathlibImports
public import ChaosF.Section6.Proofs.CoarseChainExpand

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical

noncomputable def coarseMask {I : Type*} [DecidableEq I] (S T : Finset I) (K : I → I → ℝ) (i j : I) :=
  if i ∈ S ∧ j ∈ T ∧ i ≠ j then K i j else 0

theorem coarseMask_bounds {I : Type*} [DecidableEq I] (S T : Finset I) (K : I → I → ℝ)
    (hK : ∀ i j, 0 ≤ K i j) (i j : I) : 0 ≤ coarseMask S T K i j ∧ coarseMask S T K i j ≤ K i j := by
  unfold coarseMask
  split_ifs
  · exact ⟨hK _ _,le_rfl⟩
  · exact ⟨le_rfl,hK _ _⟩

private theorem sum_mask {I : Type*} [Fintype I] [DecidableEq I] (S : Finset I) (f : I → ℝ) :
    ∑ i ∈ S, f i = ∑ i, if i ∈ S then f i else 0 := by
  calc
    _ = ∑ i ∈ univ.filter (fun i => i∈S), f i := by congr 1; ext i; simp
    _ = _ := sum_filter _ _

theorem coarseMask_symm {I : Type*} [DecidableEq I] (S : Finset I) (K : I → I → ℝ)
    (hK : ∀ i j, K i j = K j i) (i j : I) :
    coarseMask S S K i j = coarseMask S S K j i := by
  unfold coarseMask
  have hh : (i∈S ∧ j∈S ∧ i≠j) ↔ (j∈S ∧ i∈S ∧ j≠i) := by tauto
  by_cases h : i∈S ∧ j∈S ∧ i≠j
  · rw [if_pos h,if_pos (hh.mp h),hK i j]
  · rw [if_neg h,if_neg (fun h' => h (hh.mpr h'))]

theorem coarseMask_row {I : Type*} [Fintype I] [DecidableEq I] (S T : Finset I) (K : I → I → ℝ)
    (L : ℝ) (hL : 0 ≤ L) (hK : ∀ i ∈ S, ∑ j ∈ T.erase i, K i j ≤ L) :
    ∀ i, ∑ j, coarseMask S T K i j ≤ L := by
  intro i
  by_cases hi : i∈S
  · have he : ∑ j, coarseMask S T K i j = ∑ j ∈ T.erase i, K i j := by
      rw [sum_mask (T.erase i)]
      apply sum_congr rfl
      intro j _
      by_cases hh : i=j
      · subst j; simp [coarseMask]
      · simp [coarseMask,hi,hh,Ne.symm hh,mem_erase]
    rw [he]
    exact hK i hi
  · simp [coarseMask,hi,hL]

theorem coarseMask_col {I : Type*} [Fintype I] [DecidableEq I] (S T : Finset I) (K : I → I → ℝ)
    (L : ℝ) (hL : 0 ≤ L) (hK : ∀ j ∈ T, ∑ i ∈ S.erase j, K i j ≤ L) :
    ∀ j, ∑ i, coarseMask S T K i j ≤ L := by
  intro j
  have he : ∀ i, coarseMask S T K i j = coarseMask T S (fun j i => K i j) j i := by
    intro i
    unfold coarseMask
    have hh : (i∈S ∧ j∈T ∧ i≠j) ↔ (j∈T ∧ i∈S ∧ j≠i) := by tauto
    by_cases h : i∈S ∧ j∈T ∧ i≠j
    · rw [if_pos h,if_pos (hh.mp h)]
    · rw [if_neg h,if_neg (fun h' => h (hh.mpr h'))]
  simp_rw [he]
  exact coarseMask_row T S _ L hL hK j

theorem coarseMask_pair {I : Type*} [Fintype I] [DecidableEq I] (S : Finset I) (f : I → I → ℝ) :
    ∑ t : Fin 2 → I, coarseChainDistinct (fun _ => coarseMask S S f) t =
      ∑ i ∈ S, ∑ j ∈ S.erase i, f i j := by
  rw [coarseChain_pair]
  rw [sum_mask S]
  apply sum_congr rfl
  intro i _
  by_cases hi : i∈S
  · rw [if_pos hi,sum_mask (S.erase i)]
    apply sum_congr rfl
    intro j _
    by_cases hh : i=j
    · subst j; simp [coarseMask]
    · simp [coarseMask,hi,hh,Ne.symm hh,mem_erase]
  · simp [coarseMask,hi]

/-- Order the chain as j–i–k, so that the middle vertex is the centre
of the two incident factors in the statement. -/
theorem coarseMask_triple {I : Type*} [Fintype I] [DecidableEq I] (S : Finset I) (f g : I → I → ℝ)
    (hsym : ∀ i j, f i j = f j i) :
    ∑ t : Fin 3 → I, coarseChainDistinct ![coarseMask S S f,coarseMask S univ g] t =
      ∑ i ∈ S, ∑ j ∈ S.erase i, f i j * ∑ k ∈ (univ.erase i).erase j, g i k := by
  rw [coarseChain_triple,sum_comm,sum_mask S]
  apply sum_congr rfl
  intro i _
  by_cases hi : i∈S
  · rw [if_pos hi,sum_mask (S.erase i)]
    apply sum_congr rfl
    intro j _
    by_cases hj : j ∈ S.erase i
    · rw [if_pos hj]
      obtain ⟨hji,hjS⟩ := mem_erase.mp hj
      rw [sum_mask ((univ.erase i).erase j),mul_sum]
      apply sum_congr rfl
      intro k _
      by_cases hk : k ∈ (univ.erase i).erase j
      · obtain ⟨hkj,hki⟩ := by simpa only [mem_erase,mem_univ,and_true] using hk
        rw [if_pos hk]
        simp [coarseMask,hi,hjS,hji,hkj.symm,hki.symm,hsym j i,Ne.symm hji]
      · rw [if_neg hk]
        have hh : ¬(j≠i ∧ j≠k ∧ i≠k) := by
          simp only [mem_erase,mem_univ,and_true] at hk
          tauto
        simp [hh]
    · rw [if_neg hj]
      by_cases hji : j=i
      · subst j; simp
      · have hjS : j ∉ S := fun h => hj (mem_erase.mpr ⟨hji,h⟩)
        simp [coarseMask,hjS]
  · simp [coarseMask,hi]

theorem coarseMask_quad {I : Type*} [Fintype I] [DecidableEq I] (S : Finset I) (f g h : I → I → ℝ)
    (hsym : ∀ i j, f i j = f j i) :
    ∑ t : Fin 4 → I, coarseChainDistinct ![coarseMask S S f,coarseMask S S g,coarseMask S S h] t =
      ∑ i ∈ S, ∑ j ∈ S.erase i, f i j * ∑ k ∈ (S.erase i).erase j, ∑ l ∈ ((S.erase i).erase j).erase k, g i k*h k l := by
  rw [coarseChain_quad,sum_comm,sum_mask S]
  apply sum_congr rfl
  intro i _
  by_cases hi : i∈S
  · rw [if_pos hi,sum_mask (S.erase i)]
    apply sum_congr rfl
    intro j _
    by_cases hj : j∈S.erase i
    · rw [if_pos hj]
      obtain ⟨hji,hjS⟩ := mem_erase.mp hj
      rw [sum_mask ((S.erase i).erase j),mul_sum]
      apply sum_congr rfl
      intro k _
      by_cases hk : k∈(S.erase i).erase j
      · rw [if_pos hk]
        obtain ⟨hkj,hki,hkS⟩ := by simpa only [mem_erase] using hk
        rw [sum_mask (((S.erase i).erase j).erase k),mul_sum]
        apply sum_congr rfl
        intro l _
        by_cases hl : l ∈ ((S.erase i).erase j).erase k
        · obtain ⟨hlk,hlj,hli,hlS⟩ := by simpa only [mem_erase] using hl
          rw [if_pos hl]
          simp [coarseMask,hi,hjS,hkS,hlS,hji,hkj.symm,hki.symm,hlk.symm,hlj.symm,hli.symm,hsym j i,mul_assoc]
        · rw [if_neg hl]
          by_cases hlS : l∈S
          · have hh : ¬(j≠i ∧ j≠k ∧ j≠l ∧ i≠k ∧ i≠l ∧ k≠l) := by
              simp only [mem_erase] at hl
              tauto
            simp [hh]
          · simp [coarseMask,hlS]
      · rw [if_neg hk]
        by_cases hkS : k∈S
        · have hh : ¬(j≠k ∧ i≠k) := by simp only [mem_erase] at hk; tauto
          rw [mul_zero]
          apply sum_eq_zero
          intro l _
          have hh' : ¬(j≠i ∧ j≠k ∧ j≠l ∧ i≠k ∧ i≠l ∧ k≠l) := by tauto
          simp [hh']
        · simp [coarseMask,hkS]
    · rw [if_neg hj]
      by_cases hji : j=i
      · subst j; simp
      · have hjS : j∉S := fun h => hj (mem_erase.mpr ⟨hji,h⟩)
        simp [coarseMask,hjS]
  · simp [coarseMask,hi]

end ChaosF.Proofs
