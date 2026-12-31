module

public import RieszChaos.ProofsB.Cut.ChargePack

@[expose] public section
namespace RieszChaos.ProofsB
open Finset

theorem cut_charge_error (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ι : Type*) (N : ℕ) (p : ι → ℝ) (B : ι → Finset (Fin N)),
      (∀ e, (B e).Nonempty) → (∀ e, 0 ≤ p e) → ∀ A,
        |cut_pack p B (n+2) A - (∑ e ∈ A, p e)^(n+2)| ≤
          C * cut_J p B A * cut_size p B A ^ n := by
  induction n with
  | zero =>
    refine ⟨1,zero_le_one,?_⟩
    intro ι N p B hB hc A
    have h := cut_charge_recur p B hc hB 0 A
    have he : cut_pack p B 1 A = ∑ e ∈ A, p e := by simp [cut_pack]
    simpa only [he, Nat.cast_zero, zero_add, one_mul, mul_one, pow_zero, sq] using h
  | succ n ih =>
    obtain ⟨C,hC,h⟩ := ih
    refine ⟨(((n+1:ℕ):ℝ)+1) + C, by positivity, ?_⟩
    intro ι N p B hB hc A
    let S := ∑ e ∈ A, p e
    have hs : |S| ≤ cut_size p B A := le_add_of_nonneg_right (Real.sqrt_nonneg _)
    have hr := cut_charge_recur p B hc hB (n+1) A
    have hi := h ι N p B hB hc A
    have hd : |S * cut_pack p B (n+2) A - S^(n+2+1)| ≤
        cut_size p B A * (C * cut_J p B A * cut_size p B A ^ n) := by
      rw [pow_succ' S, ← mul_sub, abs_mul]
      exact mul_le_mul hs hi (abs_nonneg _) (cut_size_nonneg p B A)
    exact ((abs_sub_le _ (S * cut_pack p B (n+2) A) _).trans
      (add_le_add hr hd)).trans_eq (by ring)

theorem cut_charge_moment :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ι : Type*) [Fintype ι] (N : ℕ)
      (p : ι → ℝ) (B : ι → Finset (Fin N)),
      (∀ a, (B a).Nonempty) → (∀ a, 0 ≤ p a) →
      |∑ e, p e|^64 ≤ 2 * cut_pack p B 64 univ + K * cut_J p B univ ^ 32 := by
  obtain ⟨C,hC,he⟩ := cut_charge_error 62
  obtain ⟨K,hK,hk⟩ := cut_young64 hC
  refine ⟨K,hK,?_⟩
  intro ι _ N p B hb h3
  let S := ∑ e, p e
  let J := cut_J p B univ
  have hj : 0 ≤ J := sum_nonneg fun _ _ => sq_nonneg _
  have h := he ι N p B hb h3 univ
  change |cut_pack p B 64 univ - S^64| ≤ C * J * (|S| + Real.sqrt J)^62 at h
  have hs : |S|^64 = S^64 := Even.pow_abs (by decide : Even 64) S
  have h₁ := (neg_le_abs _).trans h
  have h₂ := hk |S| (Real.sqrt J) (abs_nonneg _) (Real.sqrt_nonneg _)
  have hpow : (Real.sqrt J)^64 = J^32 := by
    rw [show 64 = 2*32 by decide, pow_mul, Real.sq_sqrt hj]
  rw [Real.sq_sqrt hj, hpow, hs] at h₂
  have h₃ : |S|^64 ≤ 2 * cut_pack p B 64 univ + K * J^32 := by
    rw [hs]
    linarith only [h₁,h₂]
  exact h₃

end RieszChaos.ProofsB
