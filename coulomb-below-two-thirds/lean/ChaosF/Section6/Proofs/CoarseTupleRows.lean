module
public import ChaosF.Section6.Proofs.CoarseTupleKernels
public import ChaosF.Section6.Proofs.CoarseMasks
public import ChaosF.Section6.Proofs.CoarseGraphCut

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset ChaosF.S6 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

theorem coarseJ_row {F : Pred} {N : ℕ} (s A U : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hpad : scTau N ≤ pad/2)
    (hsmall : Cf*scTau N^2 ≤ 1/8) (hA : 0 ≤ A) (hU : 0 < U)
    (Z : Config N) (hv : ∀ i, ‖(Z i).2‖ ≤ U) (S : Finset (Fin N)) (m : ℕ)
    (hcomp : ∀ i ∈ S, (coarseGraphComp (coarseFullGraph F N s A U Cf Z) i).card ≤ m) :
    ∀ i ∈ S, ∑ j ∈ S.erase i, F.Jw s Z (A+1) (F.hor N) i j ≤ (m:ℝ)*8*(A+1)*jStar N := by
  intro i hi
  let G := coarseFullGraph F N s A U Cf Z
  let J := F.Jw s Z (A+1) (F.hor N)
  let B := (S.erase i).filter fun j => G.Adj i j
  have hJ0 (j : Fin N) : 0 ≤ J i j := coarseJ_nonneg _ _ _ _ _ _
  have hcap : 0 ≤ 8*(A+1)*jStar N := by unfold jStar charge scRf scRho powScale; positivity
  have hsub : B ⊆ coarseGraphComp G i := fun j hj => (coarseGraphComp_mem G i j).mpr ((mem_filter.mp hj).2.reachable)
  have hc : B.card ≤ m := (Finset.card_le_card hsub).trans (hcomp i hi)
  have he : ∑ j ∈ B, J i j = ∑ j ∈ S.erase i, J i j := by
    apply sum_subset (filter_subset _ _)
    intro j hj hj'
    have hne := (mem_erase.mp hj).1
    have ha : ¬G.Adj i j := fun ha => hj' (mem_filter.mpr ⟨hj,ha⟩)
    exact coarseFullGraph_Jzero s A U P Bs T pad Cf cf h hpad hA hU Z hv i j hne.symm ha
  rw [←he]
  calc
    _ ≤ ∑ _j ∈ B, 8*(A+1)*jStar N := sum_le_sum fun j _ => coarse_Jw_cap s Z P Bs T pad Cf cf (A+1) h hpad hsmall (by positivity) i j
    _ = (B.card:ℝ)*(8*(A+1)*jStar N) := by simp
    _ ≤ (m:ℝ)*(8*(A+1)*jStar N) := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hcap
    _ = _ := by ring

noncomputable def coarseAdjReal {N : ℕ} (G : SimpleGraph (Fin N)) (i j : Fin N) : ℝ := if G.Adj i j then 1 else 0

theorem coarseAdjReal_symm {N : ℕ} (G : SimpleGraph (Fin N)) (i j : Fin N) : coarseAdjReal G i j = coarseAdjReal G j i := by
  unfold coarseAdjReal
  by_cases h : G.Adj i j
  · simp [h,h.symm]
  · have h' : ¬ G.Adj j i := fun h' => h h'.symm
    simp [h,h']

theorem coarseAdjReal_row {N : ℕ} (G H : SimpleGraph (Fin N)) (hGH : G ≤ H) (S : Finset (Fin N)) (m : ℕ)
    (hcomp : ∀ i ∈ S, (coarseGraphComp H i).card ≤ m) :
    ∀ i ∈ S, ∑ j ∈ S.erase i, coarseAdjReal G i j ≤ (m:ℝ) := by
  intro i hi
  let D := (S.erase i).filter fun j => G.Adj i j
  have he : ∑ j ∈ S.erase i, coarseAdjReal G i j = (D.card:ℝ) := by
    rw [show D = (S.erase i).filter (fun j => G.Adj i j) from rfl,card_eq_sum_ones,Nat.cast_sum]
    simp only [Nat.cast_one,sum_filter,coarseAdjReal]
  rw [he]
  have hsub : D ⊆ coarseGraphComp H i := fun j hj => (coarseGraphComp_mem H i j).mpr ((hGH (mem_filter.mp hj).2).reachable)
  exact_mod_cast ((Finset.card_le_card hsub).trans (hcomp i hi))

theorem coarseSlow_dominates {F : Pred} {N : ℕ} (s A : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hpad : scTau N ≤ pad/2)
    (hA : 0 ≤ A) (Z : Config N) (i j : Fin N)
    (hi : ‖(Z i).2‖ ≤ logScale N^2) (hj : ‖(Z j).2‖ ≤ logScale N^2) :
    coarseAdjReal (F.cgraph s Z A) i j ≤ coarseSlow F N s A Cf (Z i) (Z j) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0<N from lt_of_lt_of_le (by decide : 0<2) h.two)
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn _
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hL,_⟩ := coarse_scale_bounds N h.two
  have hU : 0 < logScale N^2 := by nlinarith
  unfold coarseAdjReal coarseSlow
  by_cases hij : (F.cgraph s Z A).Adj i j
  · rw [if_pos hij]
    rw [Pred.cgraph,SimpleGraph.fromRel_adj] at hij
    have hvisit : ∃ t ∈ Icc F.α F.θ, ‖(F.rel s Z i j t).1‖ ≤ A*scRf N := by
      rcases hij.2 with h'|h'
      · exact h'
      · obtain ⟨t,ht,hr⟩ := h'
        refine ⟨t,ht,?_⟩
        change ‖(F.E.φ t s (Z i)).1-(F.E.φ t s (Z j)).1‖ ≤ _
        rw [norm_sub_rev]; exact hr
    obtain ⟨t,ht,hx⟩ := hvisit
    have ht' : t ∈ F.hor N := ⟨ht.1,by linarith [h.ok.length,ht.2]⟩
    have hx' : ‖(F.E.φ t s (Z i)).1-(F.E.φ t s (Z j)).1‖ ≤ (A+1)*scRf N :=
      hx.trans (mul_le_mul_of_nonneg_right (by linarith) hR.le)
    rw [if_pos (coarseEncounter_of_visit s ((A+1)*scRf N) (logScale N^2) P Bs T pad Cf cf h hpad
      (by positivity) hU _ _ hi hj ⟨t,ht',hx'⟩)]
  · rw [if_neg hij]; split_ifs <;> norm_num
end ChaosF.Proofs
