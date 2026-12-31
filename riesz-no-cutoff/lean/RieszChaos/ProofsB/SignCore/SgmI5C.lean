module

public import RieszChaos.ProofsB.SignCore.SgmI5B

/-! # Arithmetic and block bounds for `sgm_bad_ordinary` (part C)

The final polynomial bookkeeping, and the block bounds in terms of the sum of the
powers of the brackets of all marks. -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Metric
open scoped ENNReal

/-- The exponent bookkeeping of the tail estimate: with `Q = A + |e| r + 2r + 2`, the
bound `(2K N^e)^r (N^(2r) (1 + N Cm) / (2 N^Q) + N^Q m / 2)` is at most `N^(-A)` as soon
as `m ≤ 2 N^(-2Q)` and `(2K)^r (2 + Cm) ≤ N`. -/
lemma sgmj_tail_arith {N : ℝ} (hN : 2 ≤ N) {K Cm A e Q : ℝ} (r : ℕ) (hK : 0 ≤ K)
    (hCm : 0 ≤ Cm) (hA : 0 ≤ A) (hQ : Q = A + |e| * r + 2 * r + 2)
    (hcN : (2 * K) ^ r * (2 + Cm) ≤ N) (m : ℝ) (hm : m ≤ 2 * N ^ (-(2 * Q))) :
    (2 * K * N ^ e) ^ r * ((N : ℝ) ^ (2 * r) * (1 + N * Cm) / (2 * N ^ Q) + N ^ Q * m / 2)
      ≤ N ^ (-A) := by
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hpowN : ∀ x : ℝ, 0 ≤ x → 0 ≤ N ^ x := fun x _ => Real.rpow_nonneg hN0.le x
  -- the term `N^Q m / 2` is at most `N^(-Q)`
  have hQm : N ^ Q * m / 2 ≤ N ^ (-Q) := by
    have hpow : N ^ Q * N ^ (-(2 * Q)) = N ^ (-Q) := by
      rw [← Real.rpow_add hN0]
      congr 1
      ring
    have h1 : N ^ Q * m ≤ N ^ Q * (2 * N ^ (-(2 * Q))) :=
      mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg hN0.le _)
    have h2 : N ^ Q * (2 * N ^ (-(2 * Q))) = 2 * N ^ (-Q) := by
      rw [← hpow]
      ring
    linarith
  -- the first term is at most `N^(2r+1) (1+Cm) N^(-Q) / 2`
  have hfirst : (N : ℝ) ^ (2 * r) * (1 + N * Cm) / (2 * N ^ Q)
      ≤ N ^ (2 * r + 1) * (1 + Cm) * N ^ (-Q) / 2 := by
    have ha : 0 < N ^ Q := Real.rpow_pos_of_pos hN0 Q
    have hnum : (N : ℝ) ^ (2 * r) * (1 + N * Cm) ≤ N ^ (2 * r + 1) * (1 + Cm) := by
      have hp1 : (N : ℝ) ^ (2 * r) ≤ N ^ (2 * r + 1) := pow_le_pow_right₀ hN1 (by omega)
      have heq : (N : ℝ) ^ (2 * r) * (1 + N * Cm) = (N : ℝ) ^ (2 * r) + N ^ (2 * r + 1) * Cm := by
        ring
      have heq2 : (N : ℝ) ^ (2 * r + 1) * (1 + Cm) = N ^ (2 * r + 1) + N ^ (2 * r + 1) * Cm := by
        ring
      linarith
    have hinv : N ^ (-Q) = 1 / N ^ Q := by
      rw [Real.rpow_neg hN0.le, one_div]
    rw [hinv]
    have hrw : N ^ (2 * r + 1) * (1 + Cm) * (1 / N ^ Q) / 2 = N ^ (2 * r + 1) * (1 + Cm) / (2 * N ^ Q) := by
      field_simp
    rw [hrw]
    gcongr
    -- combine: the bracket is at most `N^(2r+1-Q) (2 + Cm)`
  have hbr : N ^ (2 * r + 1) * (1 + Cm) * N ^ (-Q) / 2 + N ^ (-Q)
      ≤ N ^ (2 * r + 1) * N ^ (-Q) * (2 + Cm) := by
    have hp : (N : ℝ) ^ (-Q) ≤ N ^ (2 * r + 1) * N ^ (-Q) := by
      have : (1 : ℝ) ≤ N ^ (2 * r + 1) := one_le_pow₀ hN1
      nlinarith [Real.rpow_nonneg hN0.le (-Q)]
    have hq : 0 ≤ N ^ (2 * r + 1) * N ^ (-Q) := by positivity
    nlinarith [mul_nonneg hq hCm]
  have hinner : (N : ℝ) ^ (2 * r) * (1 + N * Cm) / (2 * N ^ Q) + N ^ Q * m / 2
      ≤ N ^ (2 * r + 1) * N ^ (-Q) * (2 + Cm) := by
    linarith [hfirst, hQm, hbr]
  -- the power of the constant
  have hcst : (2 * K * N ^ e) ^ r = (2 * K) ^ r * N ^ (e * r) := by
    rw [mul_pow, ← Real.rpow_natCast (N ^ e) r, ← Real.rpow_mul hN0.le]
  have hexp : (e * r) + (2 * r + 1) - Q ≤ -A - 1 := by
    have he : e * r ≤ |e| * r := mul_le_mul_of_nonneg_right (le_abs_self e) hr0
    rw [hQ]
    linarith
  have hpow_le : (N : ℝ) ^ ((e * r) + (2 * r + 1) - Q) ≤ N ^ (-A - 1) :=
    Real.rpow_le_rpow_of_exponent_le hN1 hexp
  have hsplit : N ^ (e * r) * N ^ (2 * r + 1) * N ^ (-Q) = N ^ ((e * r) + (2 * r + 1) - Q) := by
    rw [← Real.rpow_natCast N (2 * r + 1)]
    rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
    congr 1
    push_cast
    ring
  have hNA : (N : ℝ) ^ (-A) = N * N ^ (-A - 1) := by
    have h := Real.rpow_add hN0 (1 : ℝ) (-A - 1)
    rw [Real.rpow_one, show (1 : ℝ) + (-A - 1) = -A by ring] at h
    exact h
  have hc0 : 0 ≤ (2 * K) ^ r * (2 + Cm) := by positivity
  calc (2 * K * N ^ e) ^ r * ((N : ℝ) ^ (2 * r) * (1 + N * Cm) / (2 * N ^ Q) + N ^ Q * m / 2)
      ≤ (2 * K * N ^ e) ^ r * (N ^ (2 * r + 1) * N ^ (-Q) * (2 + Cm)) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = ((2 * K) ^ r * (2 + Cm)) * (N ^ (e * r) * N ^ (2 * r + 1) * N ^ (-Q)) := by
        rw [hcst]; ring
    _ = ((2 * K) ^ r * (2 + Cm)) * N ^ ((e * r) + (2 * r + 1) - Q) := by rw [hsplit]
    _ ≤ N * N ^ ((e * r) + (2 * r + 1) - Q) := mul_le_mul_of_nonneg_right hcN (by positivity)
    _ ≤ N * N ^ (-A - 1) := mul_le_mul_of_nonneg_left hpow_le hN0.le
    _ = N ^ (-A) := hNA.symm

end RieszChaos.ProofsB
