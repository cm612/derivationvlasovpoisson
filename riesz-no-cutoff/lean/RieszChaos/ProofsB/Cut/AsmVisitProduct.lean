module

public import RieszChaos.ProofsB.Cut.AsmVisitReference

@[expose] public section
namespace RieszChaos.ProofsB

open scoped BigOperators

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 750000 in
/-- On a velocity-truncated configuration, the normalized reference switch
derivative differs from its edge sum by the two-visit weight. -/
theorem cut_asm_ref_switch_remainder (D : CutTrial) (hg : SgcPath D.α D.T D.g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ profileTimeInterval D.T,
      ∀ (i j : Fin N) (Z : Config N) (R : ℝ), 0 ≤ R →
        (∀ e ∈ cut_twoVisitFactors i j,
          ‖velocity (Z (cut_twoVisitMark i j e.2))-velocity (Z e.1)‖ ≤ R) →
        |signm D.row N * fderiv ℝ (cutSwitch D.χ D.row i j) Z (cut_asm_reference D s Z) -
          ∑ e ∈ cut_twoVisitFactors i j, signm D.row N *
            fderiv ℝ (fun X => cut_twoVisitC D.χ D.row i j X e) Z (cut_asm_reference D s Z)| ≤
          (C*(1+R))*cut_twoVisitPairs (cut_twoVisitFactors i j) (cut_twoVisitS D.row i j Z) := by
  obtain ⟨C,hC,H⟩ := cut_asm_ref_switch_edge D hg
  refine ⟨C,hC,?_⟩
  intro N hN s hs i j Z R hR hv
  let m := signm D.row N
  let V := cut_asm_reference D s Z
  let f (e : Fin N × Bool) (X : Config N) := cut_twoVisitC D.χ D.row i j X e
  have hd (e : Fin N × Bool) : HasFDerivAt (f e) (fderiv ℝ (f e) Z) Z := by
    exact (cut_swc_edge_derivative D.hχ D.row hN (cut_twoVisitMark i j e.2) e.1 Z
      (fun _ => 0)).1.hasFDerivAt
  refine cut_twoVisit_switch_fderiv D.hχ D.row i j Z V (B := C*(1+R))
    (by positivity) (fun e _ => hd e) (fun e he => ?_)
  rw [abs_mul,abs_of_nonneg (swi_m_pos D.row hN).le]
  have hS : 0 ≤ cut_twoVisitS D.row i j Z e := by
    unfold cut_twoVisitS switchS
    split_ifs <;> norm_num
  have hE := H N hN s hs (cut_twoVisitMark i j e.2) e.1 Z
  refine hE.trans ?_
  change C*cut_twoVisitS D.row i j Z e*
    (1+‖velocity (Z (cut_twoVisitMark i j e.2))-velocity (Z e.1)‖) ≤ _
  rw [mul_right_comm C (1+R)]
  exact mul_le_mul_of_nonneg_left (add_le_add_right (hv e he) 1) (mul_nonneg hC hS)

end RieszChaos.ProofsB
