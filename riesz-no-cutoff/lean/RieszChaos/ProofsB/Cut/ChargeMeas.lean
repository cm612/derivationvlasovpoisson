module

public import RieszChaos.ProofsB.Cut.ChargeVisit

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory

theorem cut_charge_piece_meas (D : CutTrial) (n : ℕ) (s : ℝ)
    {N : ℕ} (hN : 1 ≤ N) (a : CutChargeIndex N) : Measurable (cut_charge_piece D n s a) := by
  have hr := cut_triple_raw_measurable D n N s hN (cut_triple_symbol_continuous D N hN).measurable
    a.1.1 a.1.2
  have hl := (hr.abs.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc (20 * signm D.row N) (signH D.row N)))).measurable
  have hm (e : Fin N × Bool) : Measurable (fun Z : Config N => cut_twoVisitS D.row a.1.1 a.1.2 Z e) := by
    have hp : Measurable (fun Z : Config N => (Z (cut_twoVisitMark a.1.1 a.1.2 e.2),Z e.1)) :=
      (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    have h := (measurable_switchS D.row hN).comp hp
    exact h
  unfold cut_charge_piece cut_charge_weight
  exact (measurable_const.mul hl).mul (((hm a.2.1).mul (hm a.2.2)).div
    (measurable_const.add (Finset.measurable_sum _ fun e _ => hm e)))

theorem cut_charge_piece_le (D : CutTrial) (n N : ℕ) (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ Set.Icc 0 D.T) (a : CutChargeIndex N) (Z : Config N) :
    cut_charge_piece D n s a Z ≤ cut_triple_abs_visit D n N s a.1.1 a.1.2 Z := by
  have hS (b) : 0 ≤ cut_twoVisitS D.row a.1.1 a.1.2 Z b := by
    unfold cut_twoVisitS switchS; split <;> norm_num
  have h1 (b) : cut_twoVisitS D.row a.1.1 a.1.2 Z b ≤ 1 := by
    unfold cut_twoVisitS switchS; split <;> norm_num
  have hl : 0 ≤ cut_row_late D n N s a.1.1 a.1.2 Z := integral_nonneg fun _ => abs_nonneg _
  have hw : cut_charge_weight (cut_charge_factors a.1)
      (cut_twoVisitS D.row a.1.1 a.1.2 Z) a.2.1 a.2.2 ≤ 1 :=
    div_le_one_of_le₀ ((mul_le_one₀ (h1 _) (hS _) (h1 _)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun b _ => hS b)))
      (add_nonneg zero_le_one (Finset.sum_nonneg fun b _ => hS b))
  unfold cut_charge_piece
  refine (mul_le_of_le_one_right (by positivity) hw).trans ?_
  exact (mul_le_of_le_one_left hl (inv_le_one_of_one_le₀ (by exact_mod_cast hN))).trans
    (cut_charge_late_le D n N hN hs _ _ (Finset.mem_filter.mp a.1.2.property).2.ne Z)

end RieszChaos.ProofsB
