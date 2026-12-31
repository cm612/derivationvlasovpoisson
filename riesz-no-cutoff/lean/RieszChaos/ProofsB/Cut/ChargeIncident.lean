module

public import RieszChaos.ProofsB.Cut.ChargeFirst

@[expose] public section
namespace RieszChaos.ProofsB
open Finset Set MeasureTheory

theorem cut_charge_incident (D : CutTrial) (n N : ℕ) (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ Set.Icc 0 D.T) (Z : Config N) (i : Fin N) :
    cut_incident (fun a => cut_charge_piece D n s a Z) cut_charge_marks univ i ≤
      2 * cut_incident (fun e => cut_tree_block_impulse D n N s (cut_charge_visit N e) Z)
        (fun e => cut_tree_block_marks (cut_charge_visit N e)) univ i := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cut_charge_first_le D n N hN hs Z i)
    (by norm_num : (0:ℝ) ≤ 2))
  let f := fun a : CutChargeIndex N =>
    if i ∈ cut_charge_first a then |cut_charge_piece D n s a Z| else 0
  have he := Equiv.sum_comp (cut_charge_flip N) f
  rw [two_mul]
  change _ ≤ (∑ a, f a) + ∑ a, f a
  conv_rhs => rhs; rw [← he]
  rw [← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  have hm : i ∈ cut_charge_marks a → i ∈ cut_charge_first a ∨
      i ∈ cut_charge_first (cut_charge_flip N a) := by
    simp only [cut_charge_marks,cut_charge_first,cut_charge_flip,Finset.mem_insert,Finset.mem_singleton,
      Equiv.coe_fn_mk]
    tauto
  unfold f
  rw [cut_charge_flip_eq]
  split_ifs <;> first | positivity | linarith [abs_nonneg (cut_charge_piece D n s a Z)] | tauto

theorem cut_charge_J (D : CutTrial) (n N : ℕ) (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ Set.Icc 0 D.T) (Z : Config N) :
    cut_J (fun a => cut_charge_piece D n s a Z) cut_charge_marks univ ^ 32 ≤
      (4:ℝ)^32 * cut_J (fun e => cut_tree_block_impulse D n N s (cut_charge_visit N e) Z)
        (fun e => cut_tree_block_marks (cut_charge_visit N e)) univ ^ 32 := by
  rw [← mul_pow]
  refine pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) ?_ _
  unfold cut_J
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h := cut_charge_incident D n N hN hs Z i
  refine (pow_le_pow_left₀ (sum_nonneg fun _ _ => by split <;> positivity) h 2).trans_eq ?_
  rw [mul_pow]
  norm_num

end RieszChaos.ProofsB
