module

public import RieszChaos.ProofsB.Cut.AsmVisitMultiplier
public import RieszChaos.ProofsB.Cut.TwoVisitDerivative

@[expose] public section
namespace RieszChaos.ProofsB

open Set
open scoped BigOperators

/-- Truncating each characteristic edge separately gives a two-visit
remainder plus the absolute tail of the discarded edges. -/
theorem cut_asm_visit_clip_sum {ι : Type*} [DecidableEq ι] (A : Finset ι)
    {c d d' S : ι → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hc0 : ∀ e ∈ A, 0 ≤ c e) (hc1 : ∀ e ∈ A, c e ≤ 1)
    (hcS : ∀ e ∈ A, c e ≤ S e) (hdS : ∀ e ∈ A, |d' e| ≤ B*S e) :
    |(∑ e ∈ A, d e * ∏ e' ∈ A.erase e, (1-c e')) - ∑ e ∈ A, d' e| ≤
      B*cut_twoVisitPairs A S+(∑ e ∈ A, |d e-d' e|) := by
  let P (e : ι) := ∏ e' ∈ A.erase e, (1-c e')
  have hp₀ (e : ι) : 0 ≤ P e :=
    Finset.prod_nonneg fun j hj => sub_nonneg.mpr (hc1 j (Finset.mem_of_mem_erase hj))
  have hp₁ (e : ι) : P e ≤ 1 :=
    Finset.prod_le_one₀
      (fun j hj => sub_nonneg.mpr (hc1 j (Finset.mem_of_mem_erase hj)))
      (fun j hj => sub_le_self _ (hc0 j (Finset.mem_of_mem_erase hj)))
  let X := ((∑ e ∈ A, d' e*P e)-∑ e ∈ A, d' e)
  let Y := ∑ e ∈ A, (d e-d' e)*P e
  have hx : |X| ≤ B*cut_twoVisitPairs A S :=
    cut_twoVisit_derivative_sum A hB hc0 hc1 hcS hdS
  have hy : |Y| ≤ ∑ e ∈ A, |d e-d' e| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
    rw [abs_mul,abs_of_nonneg (hp₀ e)]
    exact mul_le_of_le_one_right (abs_nonneg _) (hp₁ e)
  have he : (∑ e ∈ A, d e*P e)-∑ e ∈ A, d' e = X+Y := by
    unfold X Y
    simp_rw [sub_mul,Finset.sum_sub_distrib]
    ring
  change |(∑ e ∈ A, d e*P e)-∑ e ∈ A, d' e| ≤ _
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add hx hy)

/-- Edgewise cut-off by the relative speed on the initial configuration. -/
noncomputable def cut_asm_visit_clip (D : CutTrial) (N : ℕ) (s R : ℝ) (z w : Phase) :=
  if ‖velocity z-velocity w‖ ≤ R then cut_asm_visit_multiplier D N s z w else 0

theorem cut_asm_visit_clip_meas (D : CutTrial) (hg : SgcPath D.α D.T D.g)
    {N : ℕ} (hN : 1 ≤ N) (s : ℝ) (hs : s ∈ profileTimeInterval D.T) (R : ℝ) :
    Measurable (Function.uncurry (cut_asm_visit_clip D N s R)) := by
  let A : Set (Phase × Phase) := {p | ‖velocity p.1-velocity p.2‖ ≤ R}
  have hA : MeasurableSet A :=
    measurableSet_le ((measurable_snd.comp measurable_fst).sub
      (measurable_snd.comp measurable_snd)).norm measurable_const
  exact (cut_asm_visit_multiplier_cont D hg hN s hs).measurable.indicator hA

/-- Uniform support bound of the clipped phase-pair multiplier. -/
theorem cut_asm_visit_clip_bound (D : CutTrial) (hg : SgcPath D.α D.T D.g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N → ∀ s ∈ profileTimeInterval D.T,
      ∀ R : ℝ, 0 ≤ R → ∀ z w : Phase,
        |cut_asm_visit_clip D N s R z w| ≤ C*(1+R)*switchS D.row N z w := by
  obtain ⟨C,hC,H⟩ := cut_asm_visit_multiplier_bound D hg
  refine ⟨C,hC,?_⟩
  intro N hN s hs R hR z w
  have hS : 0 ≤ switchS D.row N z w := by unfold switchS; split_ifs <;> norm_num
  unfold cut_asm_visit_clip
  split_ifs with hv
  · refine (H N hN s hs z w).trans ?_
    rw [mul_right_comm C (1+R)]
    exact mul_le_mul_of_nonneg_left (add_le_add_right hv 1) (mul_nonneg hC hS)
  · rw [abs_zero]
    positivity

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in
/-- Clipping only the single-edge multipliers separates the true reference
derivative into the E4 two-visit weight and an individual-edge tail. -/
theorem cut_asm_ref_derivative_clip (D : CutTrial) (hg : SgcPath D.α D.T D.g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N → ∀ s ∈ profileTimeInterval D.T,
      ∀ R : ℝ, 0 ≤ R → ∀ (i j : Fin N) (Z : Config N),
        let E := cut_twoVisitFactors i j
        let m := signm D.row N
        let X (e : Fin N × Bool) :=
          cut_asm_visit_multiplier D N s (Z (cut_twoVisitMark i j e.2)) (Z e.1)
        let Y (e : Fin N × Bool) :=
          cut_asm_visit_clip D N s R (Z (cut_twoVisitMark i j e.2)) (Z e.1)
        |m*fderiv ℝ (cutSwitch D.χ D.row i j) Z (cut_asm_reference D s Z) -
          ∑ e ∈ E, Y e| ≤ C*(1+R)*cut_twoVisitPairs E (cut_twoVisitS D.row i j Z) +
            ∑ e ∈ E, |X e-Y e| := by
  obtain ⟨C,hC,H⟩ := cut_asm_visit_clip_bound D hg
  refine ⟨C,hC,?_⟩
  intro N hN s hs R hR i j Z E m X Y
  have hN₀ : 1 ≤ N := by omega
  let V := cut_asm_reference D s Z
  let c (e : Fin N × Bool) (W : Config N) := cut_twoVisitC D.χ D.row i j W e
  let dc (e : Fin N × Bool) := fderiv ℝ (c e) Z
  have hc (e : Fin N × Bool) : HasFDerivAt (c e) (dc e) Z :=
    (cut_swc_edge_derivative D.hχ D.row hN₀ (cut_twoVisitMark i j e.2) e.1 Z
      (fun _ => 0)).1.hasFDerivAt
  have he : m*fderiv ℝ (cutSwitch D.χ D.row i j) Z V =
      ∑ e ∈ E, X e * ∏ e' ∈ E.erase e, (1-c e' Z) := by
    rw [show cutSwitch D.χ D.row i j = (fun W => 1 - ∏ e ∈ E, (1-c e W)) from
      funext (cut_twoVisit_switch_eq D.χ D.row i j)]
    rw [cut_twoVisit_fderiv E (fun e _ => hc e),Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [← mul_assoc]
    congr 1
    exact (cut_asm_visit_multiplier_eq D hN₀ s (cut_twoVisitMark i j e.2) e.1 Z).symm
  change |m*fderiv ℝ (cutSwitch D.χ D.row i j) Z V - ∑ e ∈ E, Y e| ≤ _
  rw [he]
  exact cut_asm_visit_clip_sum E (by positivity)
    (fun _ _ => swi_C_nonneg D.hχ ..) (fun _ _ => swi_C_le_one D.hχ ..)
    (fun _ _ => swi_C_le_S D.hχ ..)
    (fun e _ => H N hN s hs R hR (Z (cut_twoVisitMark i j e.2)) (Z e.1))

end RieszChaos.ProofsB
