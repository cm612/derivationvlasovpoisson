module

public import RieszChaos.ProofsB.Cut.TwoVisitSwitch

@[expose] public section
namespace RieszChaos.ProofsB
open Finset

variable {ι : Type*} [DecidableEq ι]

noncomputable def cut_charge_weight (A : Finset ι) (S : ι → ℝ) (a b : ι) : ℝ :=
  S a * S b / (1 + ∑ e ∈ A, S e)

theorem cut_charge_sum (A : Finset ι) {S : ι → ℝ} (hs : ∀ a, 0 ≤ S a)
    (a : ι) : ∑ b ∈ A.erase a, cut_charge_weight A S a b ≤ S a := by
  have hk := sum_nonneg (s := A) (fun b _ => hs b)
  unfold cut_charge_weight
  rw [← sum_div,← mul_sum,div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (erase_subset a A)
    (fun b _ _ => hs b)).trans (le_add_of_nonneg_left zero_le_one)) (hs a)

theorem cut_charge_pair_mass (A : Finset ι) {S : ι → ℝ} (hs : ∀ a, 0 ≤ S a)
    (hu : ∀ a, S a ≤ 1) :
    let K := ∑ a ∈ A, S a
    K*K-K ≤ cut_twoVisitPairs A S := by
  intro K
  unfold cut_twoVisitPairs
  rw [show K*K-K = ∑ a ∈ A, (S a * K - S a) by rw [sum_sub_distrib,← sum_mul]]
  refine sum_le_sum fun a ha => ?_
  rw [← mul_sum]
  have he : K = S a + ∑ b ∈ A.erase a, S b := (add_sum_erase _ _ ha).symm
  rw [he,mul_add]
  linarith only [mul_le_of_le_one_right (hs a) (hu a)]

theorem cut_charge_dom (A : Finset ι) {S : ι → ℝ} (hs : ∀ a, 0 ≤ S a)
    (hu : ∀ a, S a ≤ 1) {x : ℝ} (hx : x ≤ cut_twoVisitPairs A S / 2)
    (hx' : x ≤ ∑ e ∈ A, S e) :
    x ≤ 2 * ∑ a ∈ A, ∑ b ∈ A.erase a, cut_charge_weight A S a b := by
  let K := ∑ e ∈ A, S e
  have hk : 0 ≤ K := sum_nonneg fun e _ => hs e
  have hm : 0 ≤ cut_twoVisitPairs A S :=
    sum_nonneg fun a _ => sum_nonneg fun b _ => mul_nonneg (hs a) (hs b)
  unfold cut_charge_weight
  simp_rw [← sum_div]
  change x ≤ 2 * (cut_twoVisitPairs A S / (1+K))
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  rcases le_total K 3 with h|h
  · have hh := mul_le_mul hx (show 1+K ≤ 4 by linarith) (by positivity) (by positivity)
    linarith only [hh]
  · have hl : K*K-K ≤ cut_twoVisitPairs A S := cut_charge_pair_mass A hs hu
    have hh := mul_le_mul_of_nonneg_right (show x ≤ K from hx') (show 0 ≤ 1+K by positivity)
    nlinarith only [hh,hl,mul_le_mul_of_nonneg_right h hk]

end RieszChaos.ProofsB
