module
public import ChaosF.Section7.Proofs.CurShiftFineEvent
public import ChaosF.Section4.Proofs.RatioPrefix

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical
set_option backward.isDefEq.respectTransparency false

/-- Step-list degree controls both orientations of every subgraph
of the near graph, even when receiver selection is asymmetric. -/
theorem cur_price_degree {N : ℕ} (L : Restart N) (E : Env) (Λ : ℝ)
    (S₀ : Finset (Fin N)) (Z : Config N) (hS₀ : L.I.Prices E false Λ S₀ Z)
    (Q : Fin N→Fin N→Prop)
    (hQ : ∀ i j,Q i j→i≠j ∧ i∈S₀ ∧ j∈S₀ ∧ L.I.near E false (Z i) (Z j)) :
    (∀ i,((Finset.univ.filter (Q i)).card:ℝ)≤max 0 Λ) ∧
    ∀ j,((Finset.univ.filter (fun i=>Q i j)).card:ℝ)≤max 0 Λ := by
  have hr (i : Fin N) : ((Finset.univ.filter (Q i)).card:ℝ)≤max 0 Λ := by
    by_cases hi : i∈S₀
    · have hs : Finset.univ.filter (Q i)⊆(S₀.erase i).filter (fun j=>L.I.near E false (Z i) (Z j)) := by
        intro j hj
        obtain ⟨hne,_,hj',hnear⟩ := hQ i j (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne.symm,hj'⟩,hnear⟩
      exact (Nat.cast_le.mpr (Finset.card_le_card hs)).trans ((hS₀.degree i hi).trans (le_max_right _ _))
    · have he : Finset.univ.filter (Q i)=∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj=>hi (hQ i j (Finset.mem_filter.mp hj).2).2.1
      rw [he,Finset.card_empty,Nat.cast_zero]
      exact le_max_left _ _
  refine ⟨hr,?_⟩
  intro j
  by_cases hj : j∈S₀
  · have hs : Finset.univ.filter (fun i=>Q i j)⊆(S₀.erase j).filter (fun i=>L.I.near E false (Z j) (Z i)) := by
      intro i hi
      obtain ⟨hne,hi',_,hnear⟩ := hQ i j (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne,hi'⟩,?_⟩
      unfold Step.near at hnear ⊢
      rwa [ratio_pr_symm]
    exact (Nat.cast_le.mpr (Finset.card_le_card hs)).trans ((hS₀.degree j hj).trans (le_max_right _ _))
  · have he : Finset.univ.filter (fun i=>Q i j)=∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi=>hj (hQ i j (Finset.mem_filter.mp hi).2).2.2.1
    rw [he,Finset.card_empty,Nat.cast_zero]
    exact le_max_left _ _

theorem cur_shift_fine_near {F : Pred} {N : ℕ} (L : Restart N) (P : Prof) (Bs : ℕ→ℝ)
    (T pad Cf cf Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (χ : ℝ→ℝ) (B r : ℝ) (hB : 2*B≤scRf N) (hh : 0<L.I.h)
    (hr : r≤scRho N) (hρ : 2*scRho N≤scRf N)
    (hRd : 3*scRf N≤dPlus L.I.h N) (hε : F.E.ε N≤dPlus L.I.h N)
    (p : Config N×(Fin N→Pos)) (i j : Fin N) (f : Bool)
    (hf : curShiftFine F L χ B r f p i j) :
    L.I.near F.E false (shift p.1 p.2 i) (shift p.1 p.2 j) := by
  let Z := shift p.1 p.2
  have hv : ∃ t∈Icc L.I.a L.I.b,‖(F.rel L.I.a Z i j t).1‖≤3*scRf N := by
    cases f
    · obtain ⟨_,t,ht,hv⟩ := hf
      have H := (cap_pred_rel_errors L.I.a Z P Bs T pad Cf cf hF i j t ⟨ht.1,ht.2.trans (hL.suffix.trans hL.stop)⟩).1
      have H' := norm_sub_le (F.dz L.I.a Z i j t).1 ((F.dz L.I.a Z i j t).1-(F.rel L.I.a Z i j t).1)
      rw [sub_sub_cancel] at H'
      change ‖(F.dz L.I.a Z i j t).1‖≤2*r at hv
      exact ⟨t,ht,by linarith⟩
    · obtain ⟨_,hi,hj,t,ht,hv⟩ := hf
      have H := norm_sub_le (Tcur F L χ p.1 i j t) (Tcur F L χ p.1 j i t)
      have Hy : ‖Tcur F L χ p.1 i j t-Tcur F L χ p.1 j i t‖≤scRf N := by
        linarith [hi t ht,hj t ht,mul_nonneg hh.le (norm_nonneg (deriv (Tcur F L χ p.1 i j) t)),mul_nonneg hh.le (norm_nonneg (deriv (Tcur F L χ p.1 j i) t))]
      have H' := norm_sub_le (ycur F L χ p.1 Z i j t) (Tcur F L χ p.1 i j t-Tcur F L χ p.1 j i t)
      have he : ycur F L χ p.1 Z i j t-(Tcur F L χ p.1 i j t-Tcur F L χ p.1 j i t)=(F.rel L.I.a Z i j t).1 := by unfold ycur; abel
      rw [he] at H'
      change ‖ycur F L χ p.1 Z i j t‖≤2*r at hv
      have hR : 0≤scRf N := Real.rpow_nonneg (Nat.cast_nonneg _) _
      exact ⟨t,ht,by linarith⟩
  obtain ⟨t,ht,hv⟩ := hv
  change L.I.near F.E false (Z i) (Z j)
  unfold Step.near Step.pr
  have hbdd : BddBelow ((fun t=>max (F.E.ε N) ‖(L.I.path F.E false t (Z i)).1-(L.I.path F.E false t (Z j)).1‖) '' Icc L.I.a L.I.b) := by
    refine ⟨F.E.ε N,?_⟩
    rintro x ⟨t,ht,rfl⟩
    exact le_max_left _ _
  have H := csInf_le hbdd (mem_image_of_mem (fun t=>max (F.E.ε N) ‖(L.I.path F.E false t (Z i)).1-(L.I.path F.E false t (Z j)).1‖) ht)
  exact H.trans (max_le hε (hv.trans hRd))

end ChaosF.Proofs
