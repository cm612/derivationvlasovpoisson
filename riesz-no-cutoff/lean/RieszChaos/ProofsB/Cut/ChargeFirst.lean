module

public import RieszChaos.ProofsB.Cut.ChargeVisit

@[expose] public section
namespace RieszChaos.ProofsB
open Finset Set MeasureTheory

theorem cut_charge_visit_le (D : CutTrial) (n N : ℕ) (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ Set.Icc 0 D.T) (p : CutRowPair N) (e : ↥(cut_charge_factors p))
    (Z : Config N) :
    (∑ d : ↥((cut_charge_factors p).erase e.val), cut_charge_piece D n s ⟨p,e,d⟩ Z) ≤
      |cut_tree_block_impulse D n N s (cut_charge_visit N ⟨p,e⟩) Z| := by
  have hS (b) : 0 ≤ cut_twoVisitS D.row p.1 p.2 Z b := by
    unfold cut_twoVisitS switchS; split <;> norm_num
  have hl : 0 ≤ cut_row_late D n N s p.1 p.2 Z := integral_nonneg fun _ => abs_nonneg _
  simp only [cut_charge_piece]
  have h := cut_charge_sum (cut_charge_factors p) hS e.val
  rw [← sum_coe_sort ((cut_charge_factors p).erase e.val)] at h
  have hu := cut_charge_late_le D n N hN hs p.1 p.2 (mem_filter.mp p.2.property).2.ne Z
  have hmul := (mul_le_mul (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (N:ℝ)⁻¹)) h (sum_nonneg fun d _ => div_nonneg (mul_nonneg (hS _) (hS _))
    (add_nonneg zero_le_one (sum_nonneg fun b _ => hS b)))
    (mul_nonneg (by positivity : 0 ≤ (N:ℝ)⁻¹) (hl.trans hu)))
  rw [Finset.mul_sum] at hmul
  refine hmul.trans ?_
  · refine le_trans (le_of_eq ?_) (le_abs_self _)
    rcases e with ⟨⟨k,b⟩,he⟩
    cases b
    · rfl
    · change _ = (N:ℝ)⁻¹ * cut_triple_abs_visit D n N s p.2 p.1 Z *
        switchS D.row N (Z p.2) (Z k)
      simp only [cut_triple_abs_visit,cut_triple_raw_symm D n N s p.2 p.1]
      rfl

theorem cut_charge_first_le (D : CutTrial) (n N : ℕ) (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ Set.Icc 0 D.T) (Z : Config N) (i : Fin N) :
    cut_incident (fun a => cut_charge_piece D n s a Z) cut_charge_first univ i ≤
      cut_incident (fun e => cut_tree_block_impulse D n N s (cut_charge_visit N e) Z)
        (fun e => cut_tree_block_marks (cut_charge_visit N e)) univ i := by
  unfold cut_incident CutChargeIndex CutChargeVisit
  simp only [Fintype.sum_sigma,abs_of_nonneg (cut_charge_nonneg D n s _ Z)]
  refine sum_le_sum fun i₀ _ => sum_le_sum fun j _ => sum_le_sum fun e _ => ?_
  simp only [← cut_charge_visit_marks]
  split
  next _ => exact cut_charge_visit_le D n N hN hs ⟨i₀,j⟩ e Z
  next _ => simp

end RieszChaos.ProofsB
