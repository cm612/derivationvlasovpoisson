module

public import RieszChaos.ProofsB.Cut.PackDelete

@[expose] public section
namespace RieszChaos.ProofsB
open Finset

variable {ι : Type*} {N : ℕ} (p : ι → ℝ) (B : ι → Finset (Fin N))

noncomputable def cut_size (A : Finset ι) := |∑ e ∈ A, p e| + Real.sqrt (cut_J p B A)

theorem cut_size_nonneg (A : Finset ι) : 0 ≤ cut_size p B A := by
  unfold cut_size
  positivity

theorem cut_J_le_sq (A : Finset ι) : cut_J p B A ≤ cut_size p B A ^ 2 := by
  exact (Real.sqrt_le_iff.mp (show Real.sqrt (cut_J p B A) ≤ cut_size p B A from
    le_add_of_nonneg_left (abs_nonneg _))).2

theorem cut_J_mono {U A : Finset ι} (hA : U ⊆ A) : cut_J p B U ≤ cut_J p B A := by
  apply sum_le_sum
  intro i _
  unfold cut_incident
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => by split <;> positivity)
    (sum_le_sum_of_subset_of_nonneg hA (by intros; split <;> positivity)) _

theorem cut_size_delete (hB : ∀ e, (B e).card ≤ 3)
    (A U : Finset ι) (a : ι) (hU : cut_free B A a ⊆ U) (hA : U ⊆ A) :
    cut_size p B U ≤ 4 * cut_size p B A := by
  unfold cut_size
  have h := cut_delete_sum p B A U a hU hA
  linarith [Real.sqrt_le_sqrt (cut_J_mono p B hA),cut_neighbours_le p B hB A a,
    abs_nonneg (∑ e ∈ A, p e)]

/-- After one block is selected, deleting its neighbours costs a factor
of J after summing, without taking absolute values of all the other terms. -/
theorem cut_pack_recur (hB : ∀ e, (B e).Nonempty) (hc : ∀ e, (B e).card ≤ 3)
    (n : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ U, |cut_pack p B n U| ≤ C * cut_size p B U ^ n) (A : Finset ι) :
    |cut_pack p B (n+2) A - (∑ e ∈ A, p e) * cut_pack p B (n+1) A| ≤
      ((n:ℝ)+1) * C * 16^n * cut_J p B A * cut_size p B A ^ n := by
  have hx := cut_size_nonneg p B A
  let K := C * (16 * cut_size p B A)^n
  have hk : 0 ≤ K := by unfold K; positivity
  have hd (a : ι) := cut_pack_delete p B hB n A a hk (by
    intro U hu ha e
    have h₁ := cut_size_delete p B hc A U a hu ha
    have h₂ := cut_size_delete p B hc U (cut_free B U e) e (Subset.refl _) (filter_subset _ _)
    exact (h _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (cut_size_nonneg p B _)
      (show cut_size p B (cut_free B U e) ≤ 16 * cut_size p B A by linarith) n) hC))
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
    _ = _ := by unfold K; rw [mul_pow]; ring

end RieszChaos.ProofsB
