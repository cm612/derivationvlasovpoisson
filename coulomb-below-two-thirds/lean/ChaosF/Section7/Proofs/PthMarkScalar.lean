module

public import ChaosF.Section7.RestartDefs

/-! # Scalar absorption in the outer marker estimate -/

@[expose] public section

namespace ChaosF.Proofs

lemma pth_mark_scalar_max (Cl x : ℝ) (hx : 1 ≤ x) :
    max 1 (max (Cl * x) ((Cl * x) ^ 2)) ≤ (|Cl| + 1) ^ 2 * x ^ 2 := by
  let y := (|Cl| + 1) * x
  have hx₀ := zero_le_one.trans hx
  have hy : 1 ≤ y := hx.trans
    (le_mul_of_one_le_left hx₀ (by linarith [abs_nonneg Cl]))
  have hc : |Cl| * x ≤ y :=
    mul_le_mul_of_nonneg_right (by linarith : |Cl| ≤ |Cl| + 1) hx₀
  have hy' : y ≤ y ^ 2 := by
    rw [pow_two]
    exact le_mul_of_one_le_left (zero_le_one.trans hy) hy
  have hs : (Cl * x) ^ 2 ≤ y ^ 2 := by
    have h : |Cl * x| ≤ y := by rwa [abs_mul, abs_of_nonneg hx₀]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (Cl * x)) h 2
  change _ ≤ (|Cl| + 1) ^ 2 * x ^ 2
  rw [← mul_pow]
  exact max_le (hy.trans hy') (max_le
    (((mul_le_mul_of_nonneg_right (le_abs_self Cl) hx₀).trans hc).trans hy') hs)

theorem pth_mark_scalar (Cl g x D p m B : ℝ) (hg : 0 ≤ g) (hx : 1 ≤ x)
    (hD : 0 ≤ D) (hp : 0 ≤ p) (hm : 0 ≤ m) (hB : 0 ≤ B) :
    g * (Cl * x * D + (192 * B + 192 * (D + m) * (Cl * x) + 4 * (Cl * x) ^ 2 * p)) ≤
      200 * g * (|Cl| + 1) ^ 2 * x ^ 2 * (D + p + m + B) := by
  let Q := (|Cl| + 1) ^ 2 * x ^ 2
  have hmax := pth_mark_scalar_max Cl x hx
  have hOne : 1 ≤ Q := (le_max_left _ _).trans hmax
  have hFirst : Cl * x ≤ Q := ((le_max_left _ _).trans (le_max_right _ _)).trans hmax
  have hSq : (Cl * x) ^ 2 ≤ Q := ((le_max_right _ _).trans (le_max_right _ _)).trans hmax
  have hsum : Cl * x * D + (192 * B + 192 * (D + m) * (Cl * x) + 4 * (Cl * x) ^ 2 * p) ≤
      200 * (Q * (D + p + m + B)) := by
    nlinarith only [mul_le_mul_of_nonneg_right hFirst hD,
      mul_le_mul_of_nonneg_right hOne hB,
      mul_le_mul_of_nonneg_left hFirst (add_nonneg hD hm),
      mul_le_mul_of_nonneg_right hSq hp,
      mul_nonneg (zero_le_one.trans hOne) hD, mul_nonneg (zero_le_one.trans hOne) hp,
      mul_nonneg (zero_le_one.trans hOne) hm, mul_nonneg (zero_le_one.trans hOne) hB]
  exact (mul_le_mul_of_nonneg_left hsum hg).trans_eq (by dsimp only [Q]; ring)

end ChaosF.Proofs
