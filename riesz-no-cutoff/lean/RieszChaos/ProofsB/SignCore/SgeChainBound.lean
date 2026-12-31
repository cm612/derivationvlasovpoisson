module

public import RieszChaos.ProofsB.SignCore.SgeInterpolation

/-! # Uniform derivative estimates from the bottom and top of a differential chain -/
@[expose] public section

namespace RieszChaos.ProofsB

open Set

theorem sge_chain_bound (M k : ℕ) (hk : k ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : ℝ, 0 ≤ A → ∀ u : ℕ → ℝ → ℝ,
      (∀ j < M, ∀ x ∈ Icc (0:ℝ) (3^M), HasDerivAt (u j) (u (j+1) x) x) →
      (∀ x ∈ Icc (0:ℝ) (3^M), |u 0 x| ≤ A) →
      (∀ x ∈ Icc (0:ℝ) (3^M), |u M x| ≤ A) →
      ∀ x ∈ Icc (0:ℝ) (3^M), |u k x| ≤ C * A := by
  induction hk using Nat.decreasingInduction with
  | self => exact ⟨1,zero_le_one,fun A _ u _ _ ht x hx => by simpa using ht x hx⟩
  | of_succ k hk ih =>
    obtain ⟨C,hC,hc⟩ := ih
    refine ⟨C * 3^M + 2^k,by positivity,fun A hA u hd hb ht x hx => ?_⟩
    have hr : 0 + (3:ℝ)^k ≤ 3^M := by
      rw [zero_add]
      exact pow_le_pow_right₀ (by norm_num) (Nat.le_of_succ_le hk)
    obtain ⟨y,hy,hy'⟩ := sge_chain_point hA hd hb k (Nat.le_of_succ_le hk) 0 le_rfl hr
    have hy0 : y ∈ Icc (0:ℝ) (3^M) := ⟨hy.1,hy.2.trans hr⟩
    have hdiff := (convex_Icc (0:ℝ) (3^M)).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => (hd k hk z hz).differentiableAt)
      (fun z hz => show ‖deriv (u k) z‖ ≤ C * A by
        rw [(hd k hk z hz).deriv, Real.norm_eq_abs]
        exact hc A hA u hd hb ht z hz) hy0 hx
    simp only [Real.norm_eq_abs] at hdiff
    have hxy : |x-y| ≤ 3^M := abs_le.mpr
      ⟨by linarith [hx.1,hy0.2],by linarith [hx.2,hy0.1]⟩
    calc
      |u k x| ≤ |u k x - u k y| + |u k y| := by
        simpa using abs_add_le (u k x - u k y) (u k y)
      _ ≤ C * A * 3^M + 2^k * A :=
        add_le_add (hdiff.trans (mul_le_mul_of_nonneg_left hxy (by positivity))) hy'
      _ = _ := by ring

#print axioms sge_chain_bound

end RieszChaos.ProofsB
