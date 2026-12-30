module

public import RieszChaos.ProofsB.Cut.ChargeIndex

@[expose] public section
namespace RieszChaos.ProofsB
open Finset Set MeasureTheory

theorem cut_charge_switch (D : CutTrial) {N : ℕ} (i j : Fin N) (Z : Config N) :
    let A := cut_twoVisitFactors i j
    let S := cut_twoVisitS D.row i j Z
    |(∑ e ∈ A, cut_twoVisitC D.χ D.row i j Z e) - cutSwitch D.χ D.row i j Z| ≤
      2 * ∑ a ∈ A, ∑ b ∈ A.erase a, cut_charge_weight A S a b := by
  intro A S
  refine cut_charge_dom A (fun a => ?_) (fun a => ?_) ?_ ?_
  · unfold S cut_twoVisitS switchS; split <;> norm_num
  · unfold S cut_twoVisitS switchS; split <;> norm_num
  · rw [abs_sub_comm]
    exact cut_twoVisit_switch D.hχ _ _ _ _
  · have hh := cut_twoVisit_prod_bounds A (c := cut_twoVisitC D.χ D.row i j Z)
      (fun _ _ => swi_C_nonneg D.hχ ..) (fun _ _ => swi_C_le_one D.hχ ..)
    rw [cut_twoVisit_switch_eq,abs_of_nonneg (sub_nonneg.mpr hh.2)]
    exact (sub_le_self _ hh.1).trans (sum_le_sum fun _ _ => swi_C_le_S D.hχ ..)

theorem cut_charge_remainder (D : CutTrial) (n N : ℕ) (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ Icc 0 D.T) (Z : Config N) :
    |cut_row_rest D n N s Z| ≤ 2 * ∑ a : CutChargeIndex N, cut_charge_piece D n s a Z := by
  let f := fun (p : CutRowPair N) e d =>
    ((N:ℝ)⁻¹ * cut_row_late D n N s p.1 p.2 Z) *
      cut_charge_weight (cut_charge_factors p) (cut_twoVisitS D.row p.1 p.2 Z) e d
  rw [cut_row_rest,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)⁻¹),
    show (∑ a : CutChargeIndex N, cut_charge_piece D n s a Z) = _ from cut_charge_sum_eq f,
    Fintype.sum_sigma,Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity :
    0 ≤ (N:ℝ)⁻¹)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_coe_sort (univ.filter (i < ·)),mul_sum]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity :
    0 ≤ (N:ℝ)⁻¹)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul]
  have hx := cut_row_late_bound D n N hN hs i j (mem_filter.mp j.property).2.ne Z
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hx (cut_charge_switch D i j Z)
    (abs_nonneg _) ((abs_nonneg _).trans hx)) (by positivity : 0 ≤ (N:ℝ)⁻¹)).trans_eq ?_
  simp only [f,cut_charge_factors,← Finset.mul_sum]
  ring

end RieszChaos.ProofsB
