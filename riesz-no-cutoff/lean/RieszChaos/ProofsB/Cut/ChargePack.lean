module

public import RieszChaos.ProofsB.Cut.Moment64

@[expose] public section
namespace RieszChaos.ProofsB
open Finset

variable {ι : Type*} {N : ℕ} (p : ι → ℝ) (B : ι → Finset (Fin N))

theorem cut_charge_free (hp : ∀ a, 0 ≤ p a) (A : Finset ι) (n : ℕ) :
    ∀ U ⊆ A, |cut_pack p B n U| ≤ (∑ e ∈ A, p e)^n := by
  have ha : 0 ≤ ∑ e ∈ A, p e := sum_nonneg fun e _ => hp e
  induction n with
  | zero => intros; simp [cut_pack]
  | succ n ih =>
    intro U hu
    rw [cut_pack,pow_succ',sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (sum_le_sum (g := fun a => p a * (∑ e ∈ A, p e)^n) fun a _ => ?_)
      (sum_le_sum_of_subset_of_nonneg hu fun a _ _ => mul_nonneg (hp a) (pow_nonneg ha _))
    rw [abs_mul,abs_of_nonneg (hp a)]
    exact mul_le_mul_of_nonneg_left (ih _ ((filter_subset _ _).trans hu)) (hp a)

/-- For nonnegative summands there is no cardinality restriction on a block. -/
theorem cut_charge_recur (hp : ∀ a, 0 ≤ p a) (hB : ∀ e, (B e).Nonempty)
    (n : ℕ) (A : Finset ι) :
    |cut_pack p B (n+2) A - (∑ e ∈ A, p e) * cut_pack p B (n+1) A| ≤
      ((n:ℝ)+1) * cut_J p B A * cut_size p B A ^ n := by
  let K := cut_size p B A ^ n
  have hk : 0 ≤ K := pow_nonneg (cut_size_nonneg _ _ _) _
  have hd (a : ι) := cut_pack_delete p B hB n A a hk (by
    intro U _ hu e
    refine (cut_charge_free p B hp A n _ ((filter_subset _ _).trans hu)).trans ?_
    exact pow_le_pow_left₀ (sum_nonneg fun e _ => hp e)
      ((le_abs_self _).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))) _)
  rw [cut_pack, sum_mul, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ a ∈ A, ((n:ℝ)+1) * K * (|p a| * cut_neighbours p B A a) := by
      refine sum_le_sum fun a _ => ?_
      rw [← mul_sub, abs_mul, abs_sub_comm]
      exact (mul_le_mul_of_nonneg_left (hd a) (abs_nonneg _)).trans_eq (by ring)
    _ ≤ ((n:ℝ)+1) * K * cut_J p B A := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (cut_pair_charge p B A) (by positivity)
    _ = _ := by unfold K; ring

end RieszChaos.ProofsB
