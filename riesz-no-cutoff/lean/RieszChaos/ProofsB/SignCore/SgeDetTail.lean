module

public import RieszChaos.ProofsB.SignCore.SgeDetLimit

/-! # The finite-iterate variational tail at the good-event rate -/

@[expose] public section

namespace RieszChaos.ProofsB

theorem sge_det_tail {N n : ℕ} {K L C δ : ℝ} (hn : 1 ≤ n)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hhalf : L ≤ 1 / 2)
    (hRate : L ≤ C * (N : ℝ) ^ (-δ)) :
    K * L ^ n / (1 - L) ≤ (max 1 (2 * K) * C * (N : ℝ) ^ (-δ)) ^ n := by
  let M := max 1 (2 * K)
  have hM : 1 ≤ M := le_max_left _ _
  have hden : 0 < 1 - L := by linarith
  have hdiv : (1 - L)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ hden]
    linarith
  have hraw : K * L ^ n / (1 - L) ≤ (2 * K) * L ^ n := by
    rw [div_eq_mul_inv]
    calc
      K * L ^ n * (1 - L)⁻¹ ≤ K * L ^ n * 2 :=
        mul_le_mul_of_nonneg_left hdiv (mul_nonneg hK (pow_nonneg hL _))
      _ = (2 * K) * L ^ n := by ring
  have hMpow : M ≤ M ^ n := by simpa using pow_le_pow_right₀ hM hn
  have hp := pow_le_pow_left₀ hL hRate n
  calc
    _ ≤ (2 * K) * L ^ n := hraw
    _ ≤ M ^ n * (C * (N : ℝ) ^ (-δ)) ^ n := by
      exact mul_le_mul ((le_max_right 1 (2 * K)).trans hMpow) hp (pow_nonneg hL _)
        (pow_nonneg (zero_le_one.trans hM) _)
    _ = _ := by rw [← mul_pow, mul_assoc]

#print axioms sge_det_tail

end RieszChaos.ProofsB
