module

public import RieszChaos.ProofsB.Cut.AsmVisitProduct
public import RieszChaos.ProofsB.Cut.AsmVisitGate

@[expose] public section
namespace RieszChaos.ProofsB

open Set
open scoped BigOperators

/-- The linear sum of the reference visit amplitudes. -/
noncomputable def cut_asm_linear_visit (D : CutTrial) (n : ℕ) {N : ℕ}
    (s : ℝ) (i j : Fin N) (u : ℝ) (Z : Config N) :=
  (deriv (cut_asm_eta_smooth D N) u *
      (∑ e ∈ cut_twoVisitFactors i j, cut_twoVisitC D.χ D.row i j Z e) -
    cutEta D.χ D.row N u * (∑ e ∈ cut_twoVisitFactors i j,
      fderiv ℝ (fun X => cut_twoVisitC D.χ D.row i j X e) Z
        (cut_asm_reference D s Z))) * cut_raw D n N s i j u Z

set_option maxHeartbeats 500000 in
/-- On a velocity-truncated configuration the error between the reference
visit and its linear sum is the two-visit error from E4. -/
theorem cut_asm_visit_error (D : CutTrial) (hg : SgcPath D.α D.T D.g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ profileTimeInterval D.T,
      ∀ (i j : Fin N) (Z : Config N) (R : ℝ), 0 ≤ R →
        (∀ e ∈ cut_twoVisitFactors i j,
          ‖velocity (Z (cut_twoVisitMark i j e.2))-velocity (Z e.1)‖ ≤ R) →
        ∀ n : ℕ, ∀ u : ℝ, 0 ≤ u →
          |signm D.row N * (cut_asm_visit_jet D n s i j u Z-cut_asm_linear_visit D n s i j u Z)| ≤
            C*(1+R)*(|cut_raw D n N s i j u Z| *
              cut_twoVisitPairs (cut_twoVisitFactors i j) (cut_twoVisitS D.row i j Z)) := by
  obtain ⟨A,hA,ha⟩ := cut_asm_gate_deriv_support D
  obtain ⟨B,hB,hb⟩ := cut_asm_ref_switch_remainder D hg
  refine ⟨A+B,by positivity,?_⟩
  intro N hN s hs i j Z R hR hv n u hu
  let m := signm D.row N
  let S := cut_twoVisitPairs (cut_twoVisitFactors i j) (cut_twoVisitS D.row i j Z)
  let L := cut_raw D n N s i j u Z
  let η := cutEta D.χ D.row N u
  let d := deriv (cut_asm_eta_smooth D N) u
  let C := cutSwitch D.χ D.row i j Z - ∑ e ∈ cut_twoVisitFactors i j, cut_twoVisitC D.χ D.row i j Z e
  let V := fderiv ℝ (cutSwitch D.χ D.row i j) Z (cut_asm_reference D s Z) -
    ∑ e ∈ cut_twoVisitFactors i j,
      fderiv ℝ (fun X => cut_twoVisitC D.χ D.row i j X e) Z (cut_asm_reference D s Z)
  have hd : |m*d| ≤ A := (ha N hN u).trans (by split_ifs <;> linarith)
  have hC : |C| ≤ S / 2 := cut_twoVisit_switch D.hχ D.row i j Z
  have hS : 0 ≤ S := by linarith [abs_nonneg C]
  have hV : |m*V| ≤ B*(1+R)*S := by
    simpa only [V,mul_sub,Finset.mul_sum] using hb N hN s hs i j Z R hR hv
  have ha₀ := D.hχ.mem_Icc (div_nonneg hu (mul_nonneg (show (0:ℝ) ≤ 20 by norm_num) (swi_m_pos D.row hN).le))
  have hη₀ : 0 ≤ η := by unfold η cutEta; linarith [ha₀.2]
  have hη₁ : η ≤ 1 := by unfold η cutEta; linarith [ha₀.1]
  have he : m*(cut_asm_visit_jet D n s i j u Z-cut_asm_linear_visit D n s i j u Z) =
      (m*d*C-η*(m*V))*L := by
    unfold cut_asm_visit_jet cut_asm_linear_visit m d C V η L
    ring
  change |m*(cut_asm_visit_jet D n s i j u Z-cut_asm_linear_visit D n s i j u Z)| ≤ _
  rw [he,abs_mul]
  calc
    _ ≤ (|m*d*C|+|η*(m*V)|)*|L| := by
      have hsub : |m*d*C-η*(m*V)| ≤ |m*d*C|+|η*(m*V)| := by
        simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (m*d*C) (-(η*(m*V)))
      exact mul_le_mul_of_nonneg_right hsub (abs_nonneg L)
    _ ≤ (A*(S/2)+1*(B*(1+R)*S))*|L| := by
      rw [abs_mul (m*d) C,abs_mul η (m*V),abs_of_nonneg hη₀]
      exact mul_le_mul_of_nonneg_right
        (add_le_add (mul_le_mul hd hC (abs_nonneg _) hA)
          (mul_le_mul hη₁ hV (abs_nonneg _) zero_le_one)) (abs_nonneg L)
    _ ≤ (A+B)*(1+R)*(|L| *S) := by
      have hAR : A*(S/2) ≤ A*(1+R)*S := by
        have h₀ : S/2 ≤ (1+R)*S := by nlinarith [mul_nonneg hR hS]
        exact (mul_le_mul_of_nonneg_left h₀ hA).trans_eq (by ring)
      calc
        _ ≤ (A*(1+R)*S+B*(1+R)*S)*|L| := by rw [one_mul]; gcongr
        _ = _ := by ring

end RieszChaos.ProofsB
