module

public import ChaosF.MathlibImports
public import ChaosF.Barrier.Defs

/-! # Section 13, B5 (cluster tail): the gain of the designated labels, on the reals.

`ct_gain_B`: with `S ≥ √(2B) S_μ`, `k ≥ Bμ`, `κ p ≤ μ S_μ^θ` (the gain of `ClusterScales`) and `2A+1 ≤ 2Bc₃κ`,
the designated sum `2k·c₃S^θ` is at least `(2A+1) p`.  Helpers prefixed `ct_`. -/

@[expose] public section

namespace ChaosF.BarrierProofs

/-- The designated gain: `2k c₃ S^θ ≥ (2A+1) p`. -/
theorem ct_gain_B (θ : ℕ) (hθ : 1 ≤ θ) (A B c3 κ p μ Sm S k : ℝ) (hB : 1 ≤ B) (hc3 : 0 < c3)
    (hκ : 0 < κ) (hBbig : 2 * A + 1 ≤ 2 * B * c3 * κ) (hp : 0 ≤ p) (hSm : 0 ≤ Sm) (hμ : 1 ≤ μ)
    (hgain : κ * p ≤ μ * Sm ^ θ) (hkB : B * μ ≤ k) (hS : Real.sqrt (2 * B) * Sm ≤ S) :
    (2 * A + 1) * p ≤ 2 * k * (c3 * S ^ θ) := by
  have h2B : (1 : ℝ) ≤ Real.sqrt (2 * B) := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 2 * B by linarith)
    rwa [Real.sqrt_one] at this
  have hW : 1 ≤ Real.sqrt (2 * B) ^ θ := one_le_pow₀ h2B
  have hV : 0 ≤ Sm ^ θ := pow_nonneg hSm θ
  have hSθ : Real.sqrt (2 * B) ^ θ * Sm ^ θ ≤ S ^ θ := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by linarith) hSm) hS θ
  have hc3S : c3 * (Real.sqrt (2 * B) ^ θ * Sm ^ θ) ≤ c3 * S ^ θ :=
    mul_le_mul_of_nonneg_left hSθ hc3.le
  have hBμ : 0 ≤ B * μ := by nlinarith
  have hk : 2 * (B * μ) ≤ 2 * k := by linarith
  have h3 : 2 * (B * μ) * (c3 * (Real.sqrt (2 * B) ^ θ * Sm ^ θ)) ≤ 2 * k * (c3 * S ^ θ) :=
    mul_le_mul hk hc3S (mul_nonneg hc3.le (mul_nonneg (by linarith) hV)) (by linarith [hBμ])
  have h4 : 2 * (B * μ) * (c3 * Sm ^ θ) ≤ 2 * (B * μ) * (c3 * (Real.sqrt (2 * B) ^ θ * Sm ^ θ)) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    have : c3 * Sm ^ θ ≤ c3 * (Real.sqrt (2 * B) ^ θ * Sm ^ θ) := by
      apply mul_le_mul_of_nonneg_left _ hc3.le
      nlinarith
    exact this
  have h5 : κ * p * (2 * B * c3) ≤ μ * Sm ^ θ * (2 * B * c3) :=
    mul_le_mul_of_nonneg_right hgain (mul_nonneg (by linarith) hc3.le)
  have h6 : (2 * A + 1) * p ≤ 2 * B * c3 * κ * p := mul_le_mul_of_nonneg_right hBbig hp
  have h7 : 2 * (B * μ) * (c3 * Sm ^ θ) = μ * Sm ^ θ * (2 * B * c3) := by ring
  linarith [h3, h4, h5, h6, h7]

end ChaosF.BarrierProofs
