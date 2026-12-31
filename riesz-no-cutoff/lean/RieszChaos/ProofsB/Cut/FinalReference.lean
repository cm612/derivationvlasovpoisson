module

public import RieszChaos.ProofsB.Cut.AsmVisitReference

@[expose] public section
namespace RieszChaos.ProofsB

open Set

theorem cut_final_reference (D : CutTrial) (hg : SgcPath D.α D.T D.g)
    {N : ℕ} (hN : 1 ≤ N) (s : ℝ) (hs : s ∈ profileTimeInterval D.T) (i j : Fin N) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ Z : Config N,
      |fderiv ℝ (cutSwitch D.χ D.row i j) Z (cut_asm_reference D s Z)| ≤
        K * (1 + 2 * ∑ k, ‖velocity (Z k)‖) := by
  classical
  obtain ⟨B,hB,H⟩ := cut_asm_ref_switch_edge D hg
  let E := cut_twoVisitFactors i j
  let c (e : Fin N × Bool) (W : Config N) := cut_twoVisitC D.χ D.row i j W e
  have hm := signm_pos D.row hN
  refine ⟨E.card * (B/signm D.row N),by positivity,?_⟩
  intro Z
  let L := ∑ k, ‖velocity (Z k)‖
  have hL (k : Fin N) : ‖velocity (Z k)‖ ≤ L :=
    Finset.single_le_sum (f := fun k => ‖velocity (Z k)‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ k)
  have hc : ∀ e ∈ E, HasFDerivAt (c e) (fderiv ℝ (c e) Z) Z :=
    fun e _ => (cut_swc_edge_derivative D.hχ D.row hN
      (cut_twoVisitMark i j e.2) e.1 Z (fun _ => 0)).1.hasFDerivAt
  rw [show cutSwitch D.χ D.row i j = (fun W => 1 - ∏ e ∈ E, (1 - c e W)) from
    funext (cut_twoVisit_switch_eq D.χ D.row i j), cut_twoVisit_fderiv E hc, mul_assoc,
    ← nsmul_eq_mul, ← Finset.sum_const]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he => ?_)
  have hp₀ : 0 ≤ ∏ z ∈ E.erase e, (1 - c z Z) :=
    Finset.prod_nonneg fun z _ => sub_nonneg.mpr (swi_C_le_one D.hχ _ _ _ _)
  have hp₁ : (∏ z ∈ E.erase e, (1 - c z Z)) ≤ 1 :=
    Finset.prod_le_one₀ (fun z _ => sub_nonneg.mpr (swi_C_le_one D.hχ _ _ _ _))
      (fun z _ => sub_le_self _ (swi_C_nonneg D.hχ _ _ _ _))
  rw [abs_mul, abs_of_nonneg hp₀]
  refine (mul_le_of_le_one_right (abs_nonneg _) hp₁).trans ?_
  let l := cut_twoVisitMark i j e.2
  rw [div_mul_eq_mul_div, le_div_iff₀ hm, mul_comm]
  refine (H N hN s hs l e.1 Z).trans ?_
  have hS : switchS D.row N (Z l) (Z e.1) ≤ 1 := by unfold switchS; split <;> norm_num
  refine mul_le_mul (mul_le_of_le_one_right hB hS) (add_le_add le_rfl ?_) (by positivity) hB
  exact (norm_sub_le _ _).trans ((add_le_add (hL l) (hL e.1)).trans_eq (two_mul L).symm)

end RieszChaos.ProofsB
