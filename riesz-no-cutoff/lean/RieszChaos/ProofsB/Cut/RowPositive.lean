module

public import RieszChaos.ProofsB.Cut.RowLate

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Finset

noncomputable def cut_row_positive (D : CutTrial) (n N : ℕ) (s : ℝ) (Z : Config N) :=
  (N:ℝ)⁻¹ * ∑ i, ∑ j ∈ univ.filter (i < ·),
    cut_row_late D n N s i j Z *
      cut_twoVisitPairs (cut_twoVisitFactors i j) (cut_twoVisitS D.row i j Z)

theorem cut_row_positive_dom (D : CutTrial) (n N : ℕ) (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ Icc 0 D.T) (Z : Config N) :
    |cut_row_rest D n N s Z| ≤ cut_row_positive D n N s Z := by
  rw [cut_row_rest,cut_row_positive,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)⁻¹)]
  refine mul_le_mul_of_nonneg_left (le_trans (Finset.abs_sum_le_sum_abs _ _)
    (sum_le_sum fun i _ => le_trans (Finset.abs_sum_le_sum_abs _ _)
      (sum_le_sum fun j hj => ?_))) (by positivity)
  rw [abs_mul,abs_sub_comm]
  have hb := cut_twoVisit_switch D.hχ D.row i j Z
  exact mul_le_mul (cut_row_late_bound D n N hN hs i j (mem_filter.mp hj).2.ne Z)
    (hb.trans (by linarith only [hb,abs_nonneg (cutSwitch D.χ D.row i j Z -
      ∑ e ∈ cut_twoVisitFactors i j, cut_twoVisitC D.χ D.row i j Z e)])) (abs_nonneg _)
    (integral_nonneg fun _ => abs_nonneg _)

def cut_row_positive_at (D : CutTrial) : Prop :=
  cut_uniform D (fun N => (N:ℝ)^(-192/100:ℝ)) fun n N s B =>
    let X := fun Z => cut_row_positive D n N s Z ^ 64
    Integrable X (productLaw (D.F N) s N) ∧ (∫ Z, X Z ∂productLaw (D.F N) s N) ≤ B

end RieszChaos.ProofsB
