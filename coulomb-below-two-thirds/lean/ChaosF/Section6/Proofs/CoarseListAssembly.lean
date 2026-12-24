module
public import ChaosF.Section6.Proofs.CoarseTupleRows
public import ChaosF.Section6.Proofs.CoarseGraphList

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Finset ChaosF.S6 Classical
set_option backward.isDefEq.respectTransparency false

structure CoarseRetained (F : Pred) (N : ℕ) (s A U Cf Λ : ℝ) (Z : Config N) (S : Finset (Fin N)) : Prop where
  graphClosed : ∀ i ∈ S, ∀ j, (coarseFullGraph F N s A U Cf Z).Reachable i j → j ∈ S
  graphSmall : ∀ i ∈ S, (coarseGraphComp (coarseFullGraph F N s A U Cf Z) i).card ≤ 2000
  velocity : ∀ i ∈ S, ‖(Z i).2‖ ≤ logScale N^2
  rows : ∀ i ∈ S, ∑ j ∈ univ.erase i, (F.bplus s Z i j+F.crow s Z i j+F.drow s Z i j) ≤ Λ
  cols : ∀ j, ∑ i ∈ S.erase j, (F.bplus s Z i j+F.crow s Z i j+F.drow s Z i j) ≤ Λ

theorem coarse_retained_det {F : Pred} {N : ℕ} (s A U Cf Λ : ℝ) (Z : Config N) (D : Finset (Fin N))
    (hrow : ∀ i ∉ D, ∑ j ∈ univ.erase i, (F.bplus s Z i j+F.crow s Z i j+F.drow s Z i j) ≤ Λ)
    (hcol : ∀ j, ∑ i ∈ Dᶜ.erase j, (F.bplus s Z i j+F.crow s Z i j+F.drow s Z i j) ≤ Λ) :
    ∃ S : Finset (Fin N), CoarseRetained F N s A U Cf Λ Z S ∧
      Sᶜ.card ≤ (univ.filter fun i => 2000 < (coarseGraphComp (coarseFullGraph F N s A U Cf Z) i).card).card+
        2000*(D.card+(univ.filter fun i : Fin N => logScale N^2 < ‖(Z i).2‖).card) := by
  classical
  let Agraph := coarseFullGraph F N s A U Cf Z
  let V := univ.filter fun i : Fin N => logScale N^2 < ‖(Z i).2‖
  obtain ⟨S,hclosed,hsmall,hdis,hS⟩ := coarseGraph_list Agraph 2000 (D ∪ V)
  have hsub : S ⊆ Dᶜ := fun i hi => mem_compl.mpr fun hd => (disjoint_left.mp hdis) hi (mem_union_left _ hd)
  have hvelocity : ∀ i ∈ S, ‖(Z i).2‖ ≤ logScale N^2 := by
    intro i hi
    by_contra! hv
    exact (disjoint_left.mp hdis) hi (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hv⟩))
  have hnn (i j : Fin N) : 0 ≤ F.bplus s Z i j+F.crow s Z i j+F.drow s Z i j := by
    rw [coarseRow_eq]
    exact mul_nonneg (by norm_num) (coarseRow_nonneg _ _ _ _ _)
  refine ⟨S,⟨hclosed,hsmall,hvelocity,fun i hi => hrow i (mem_compl.mp (hsub hi)),?_⟩,?_⟩
  · intro j
    refine (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hnn i j)).trans (hcol j)
    intro i hi
    exact mem_erase.mpr ⟨(mem_erase.mp hi).1,hsub (mem_erase.mp hi).2⟩
  · exact hS.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Finset.card_union_le _ _)) _)

theorem coarse_retained_BC_rows {F : Pred} {N : ℕ} (s A U Cf Λ : ℝ) (Z : Config N) (S : Finset (Fin N))
    (hN : 2 ≤ N) (hS : CoarseRetained F N s A U Cf Λ Z S) :
    (∀ i ∈ S, ∑ j ∈ univ.erase i, F.crow s Z i j ≤ Λ) ∧
    (∀ j, ∑ i ∈ S.erase j, F.crow s Z i j ≤ Λ) ∧
    (∀ i ∈ S, ∑ j ∈ S.erase i, min 1 (F.Bw s Z (Icc F.α F.θ) i j) ≤ Λ) := by
  classical
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1≤N by omega)
  have hg4 : 1 ≤ gz 4 N := Real.one_le_rpow hn1 (by norm_num [eta])
  have hb0 (i j : Fin N) : 0 ≤ F.bplus s Z i j := by
    unfold Pred.bplus
    rw [coarseB_eq]
    exact le_min zero_le_one (mul_nonneg (by unfold gz; positivity) (coarseB_nonneg _ _ _ _ _))
  have hc0 (i j : Fin N) : 0 ≤ F.crow s Z i j := by rw [coarseCrow_eq]; unfold coarseCrow gz; positivity
  have hd0 (i j : Fin N) : 0 ≤ F.drow s Z i j := by
    unfold Pred.drow
    rw [coarseC_eq]
    exact le_min zero_le_one (div_nonneg (mul_nonneg (by unfold gz; positivity) (coarseC_nonneg _ _ _ _ _)) (by unfold scRf powScale; positivity))
  have hc_le (i j : Fin N) : F.crow s Z i j ≤ F.bplus s Z i j+F.crow s Z i j+F.drow s Z i j := by linarith [hb0 i j,hd0 i j]
  have hb_le (i j : Fin N) : min 1 (F.Bw s Z (Icc F.α F.θ) i j) ≤ F.bplus s Z i j := by
    unfold Pred.bplus
    apply min_le_min le_rfl
    rw [coarseB_eq]
    simpa using mul_le_mul_of_nonneg_right hg4 (coarseB_nonneg F N s _ _)
  refine ⟨fun i hi => (sum_le_sum fun j _ => hc_le i j).trans (hS.rows i hi),
    fun j => (sum_le_sum fun i _ => hc_le i j).trans (hS.cols j),?_⟩
  intro i hi
  calc
    _ ≤ ∑ j ∈ S.erase i, F.bplus s Z i j := sum_le_sum fun j _ => hb_le i j
    _ ≤ ∑ j ∈ univ.erase i, F.bplus s Z i j := sum_le_sum_of_subset_of_nonneg
      (erase_subset_erase i (subset_univ _)) (fun j _ _ => hb0 i j)
    _ ≤ ∑ j ∈ univ.erase i, (F.bplus s Z i j+F.crow s Z i j+F.drow s Z i j) := sum_le_sum fun j _ => by linarith [hc0 i j,hd0 i j]
    _ ≤ _ := hS.rows i hi
end ChaosF.Proofs
