module

public import RieszChaos.ProofsB.Cut.AsmVisitClip
public import RieszChaos.ProofsB.Cut.AsmVisitGate

@[expose] public section
namespace RieszChaos.ProofsB

open Set
open scoped BigOperators

/-- The time-local normalized reference visit with only its characteristic
edge derivatives clipped. -/
noncomputable def cut_asm_normalized_visit_clip (D : CutTrial) (n : ℕ) {N : ℕ}
    (s R : ℝ) (i j : Fin N) (u : ℝ) (Z : Config N) :=
  (signm D.row N * deriv (cut_asm_eta_smooth D N) u *
      (∑ e ∈ cut_twoVisitFactors i j, cut_twoVisitC D.χ D.row i j Z e) -
    cutEta D.χ D.row N u * (∑ e ∈ cut_twoVisitFactors i j,
      cut_asm_visit_clip D N s R (Z (cut_twoVisitMark i j e.2)) (Z e.1))) *
    cut_raw D n N s i j u Z

/-- Sum of the absolute tails discarded from the reference derivative,
with truncation applied to each edge's own relative velocity. -/
noncomputable def cut_asm_visit_clip_tail (D : CutTrial) {N : ℕ}
    (s R : ℝ) (i j : Fin N) (Z : Config N) :=
  ∑ e ∈ cut_twoVisitFactors i j,
    |cut_asm_visit_multiplier D N s (Z (cut_twoVisitMark i j e.2)) (Z e.1) -
      cut_asm_visit_clip D N s R (Z (cut_twoVisitMark i j e.2)) (Z e.1)|

set_option maxHeartbeats 550000 in
/-- On all configurations, the clipped linear reference visit differs
from the exact reference jet by the E4 two-visit weight and the edge tails. -/
theorem cut_asm_ref_visit_clip_error (D : CutTrial) (hg : SgcPath D.α D.T D.g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N → ∀ s ∈ profileTimeInterval D.T,
      ∀ R : ℝ, 0 ≤ R → ∀ (i j : Fin N) (Z : Config N) (n : ℕ) (u : ℝ), 0 ≤ u →
        |signm D.row N*cut_asm_visit_jet D n s i j u Z -
            cut_asm_normalized_visit_clip D n s R i j u Z| ≤
          |cut_raw D n N s i j u Z| *
            (C*(1+R)*cut_twoVisitPairs (cut_twoVisitFactors i j) (cut_twoVisitS D.row i j Z) +
              cut_asm_visit_clip_tail D s R i j Z) := by
  obtain ⟨A,hA,ha⟩ := cut_asm_gate_deriv_support D
  obtain ⟨B,hB,hb⟩ := cut_asm_ref_derivative_clip D hg
  refine ⟨A+B,by positivity,?_⟩
  intro N hN s hs R hR i j Z n u hu
  have hN₀ : 1 ≤ N := by omega
  let m := signm D.row N
  let S := cut_twoVisitPairs (cut_twoVisitFactors i j) (cut_twoVisitS D.row i j Z)
  let T := cut_asm_visit_clip_tail D s R i j Z
  let L := cut_raw D n N s i j u Z
  let η := cutEta D.χ D.row N u
  let d := deriv (cut_asm_eta_smooth D N) u
  let C := cutSwitch D.χ D.row i j Z -
    ∑ e ∈ cut_twoVisitFactors i j, cut_twoVisitC D.χ D.row i j Z e
  let V := m*fderiv ℝ (cutSwitch D.χ D.row i j) Z (cut_asm_reference D s Z) -
    ∑ e ∈ cut_twoVisitFactors i j, cut_asm_visit_clip D N s R (Z (cut_twoVisitMark i j e.2)) (Z e.1)
  have hd : |m*d| ≤ A := (ha N hN₀ u).trans (by split_ifs <;> linarith)
  have hC : |C| ≤ S/2 := cut_twoVisit_switch D.hχ D.row i j Z
  have hS : 0 ≤ S := by linarith [abs_nonneg C]
  have hV : |V| ≤ B*(1+R)*S+T := hb N hN s hs R hR i j Z
  have ha₀ := D.hχ.mem_Icc (div_nonneg hu
    (mul_nonneg (show (0:ℝ) ≤ 20 by norm_num) (swi_m_pos D.row hN₀).le))
  have hη₀ : 0 ≤ η := by unfold η cutEta; linarith [ha₀.2]
  have hη₁ : η ≤ 1 := by unfold η cutEta; linarith [ha₀.1]
  have he : m*cut_asm_visit_jet D n s i j u Z -
      cut_asm_normalized_visit_clip D n s R i j u Z = (m*d*C-η*V)*L := by
    unfold cut_asm_visit_jet cut_asm_normalized_visit_clip m d C V η L
    ring
  change |m*cut_asm_visit_jet D n s i j u Z-cut_asm_normalized_visit_clip D n s R i j u Z| ≤ _
  rw [he,abs_mul]
  calc
    _ ≤ (|m*d*C|+|η*V|)*|L| := by
      have hsub : |m*d*C-η*V| ≤ |m*d*C|+|η*V| := by
        rw [sub_eq_add_neg,← abs_neg (η*V)]
        exact abs_add_le _ _
      exact mul_le_mul_of_nonneg_right hsub (abs_nonneg L)
    _ ≤ (A*(S/2)+(B*(1+R)*S+T))*|L| := by
      rw [abs_mul (m*d) C,abs_mul η V,abs_of_nonneg hη₀]
      exact mul_le_mul_of_nonneg_right
        (add_le_add (mul_le_mul hd hC (abs_nonneg _) hA)
          ((mul_le_mul hη₁ hV (abs_nonneg _) zero_le_one).trans_eq (one_mul _))) (abs_nonneg L)
    _ ≤ |L| *((A+B)*(1+R)*S+T) := by
      have hp : A*(S/2) ≤ A*(1+R)*S := by
        have h₀ : S/2 ≤ (1+R)*S := by nlinarith [mul_nonneg hR hS]
        exact (mul_le_mul_of_nonneg_left h₀ hA).trans_eq (by ring)
      calc
        _ ≤ (A*(1+R)*S+(B*(1+R)*S+T))*|L| :=
          mul_le_mul_of_nonneg_right (add_le_add_left hp _) (abs_nonneg L) |>.trans_eq (by ring)
        _ = _ := by ring

end RieszChaos.ProofsB
