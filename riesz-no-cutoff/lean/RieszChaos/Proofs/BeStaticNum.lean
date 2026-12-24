module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Numerical bounds for the static error estimate (FILE 3, pure real arithmetic)

Each lemma bounds one term of the decomposition with `N = r^2`, `δ = u^2`, `r = √N`, `u = √δ`.
-/

@[expose] public section

namespace RieszChaos.Proofs

theorem be_sqrt_sq_mul (a X : ℝ) (ha : 0 ≤ a) (hX : 0 ≤ X) : √(a ^ 2 * X) = a * √X := by
  rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

theorem be_sqrt_le_div (Y Y' u : ℝ) (hY' : 0 ≤ Y') (hu : 0 < u) (h : Y ≤ Y' / u ^ 2) :
    √Y ≤ √Y' * (1 / u) := by
  have hsq : (√Y' * (1 / u)) ^ 2 = Y' / u ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hY']; ring
  have h2 : Y ≤ (√Y' * (1 / u)) ^ 2 := by rw [hsq]; exact h
  calc √Y ≤ √((√Y' * (1 / u)) ^ 2) := Real.sqrt_le_sqrt h2
    _ = √Y' * (1 / u) := Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (one_div_nonneg.mpr hu.le))

theorem be_sqrt_N_ge_one (N : ℝ) (hN : 1 ≤ N) : 1 ≤ √N := by
  rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
  exact Real.sqrt_le_sqrt hN

/-- `(N²)⁻¹ · N²·2Cg(Aδ) ≤ 2 Cg A √N δ`. -/
theorem be_tA1 (N δ Cg A : ℝ) (hN : 1 ≤ N) (hδ : 0 ≤ δ) (hCg : 0 ≤ Cg) (hA : 0 ≤ A) :
    ((N ^ 2)⁻¹) * (N ^ 2 * (2 * (Cg * (A * δ)))) ≤ 2 * Cg * A * (√N * δ) := by
  have hN0 : 0 < N := by linarith
  have key : ((N ^ 2)⁻¹) * (N ^ 2 * (2 * (Cg * (A * δ)))) = 2 * Cg * A * δ := by
    field_simp
  rw [key]
  have h1 := be_sqrt_N_ge_one N hN
  have hc : 0 ≤ 2 * Cg * A * δ := by positivity
  nlinarith [mul_nonneg hc (sub_nonneg.2 h1)]

/-- `(N²)⁻¹ · 3·N²·Cg√N·2Aδ = 6 Cg A √N δ`. -/
theorem be_tA3 (N δ Cg A : ℝ) (hN : 1 ≤ N) :
    ((N ^ 2)⁻¹) * (3 * (N ^ 2 * (Cg * √N * (2 * (A * δ))))) = 6 * Cg * A * (√N * δ) := by
  have hN0 : N ≠ 0 := by linarith
  have hN2 : N ^ 2 ≠ 0 := pow_ne_zero 2 hN0
  field_simp
  ring

/-- `(N²)⁻¹ · N · √(4N³ X²) = 4 Cg A √N δ` for `X = Cg·2Aδ`. -/
theorem be_sqrt_cube_sq (N X : ℝ) (hN : 0 ≤ N) (hX : 0 ≤ X) :
    √(4 * N ^ 3 * X ^ 2) = 2 * N * √N * X := by
  have hr : √N ^ 2 = N := Real.sq_sqrt hN
  have e : 4 * N ^ 3 * X ^ 2 = (2 * N * √N * X) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, hr]; ring
  rw [e, Real.sqrt_sq]
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hN) (Real.sqrt_nonneg _)) hX

theorem be_tA5 (N δ Cg A : ℝ) (hN : 1 ≤ N) (hδ : 0 ≤ δ) (hCg : 0 ≤ Cg) (hA : 0 ≤ A) :
    ((N ^ 2)⁻¹) * (N * √(4 * N ^ 3 * (Cg * (2 * (A * δ))) ^ 2)) = 4 * Cg * A * (√N * δ) := by
  have hN0 : 0 < N := by linarith
  have hX : 0 ≤ Cg * (2 * (A * δ)) := by positivity
  rw [be_sqrt_cube_sq N _ hN0.le hX]
  have hr : √N ^ 2 = N := Real.sq_sqrt hN0.le
  have hsN : 0 < √N := Real.sqrt_pos.mpr hN0
  generalize √N = s at hr hsN ⊢
  subst hr
  field_simp
  ring

/-- `(N²)⁻¹ · 2 · √(4N³Cq²) = 4 Cq /√N`. -/
theorem be_tA6 (N Cq : ℝ) (hN : 1 ≤ N) (hCq : 0 ≤ Cq) :
    ((N ^ 2)⁻¹) * (2 * √(4 * N ^ 3 * Cq ^ 2)) = 4 * Cq * (1 / √N) := by
  have hN0 : 0 < N := by linarith
  rw [be_sqrt_cube_sq N Cq hN0.le hCq]
  have hr : √N ^ 2 = N := Real.sq_sqrt hN0.le
  have hsN : 0 < √N := Real.sqrt_pos.mpr hN0
  generalize √N = s at hr hsN ⊢
  subst hr
  field_simp
  ring

theorem be_sqrt_cube4 (N Y : ℝ) (hN : 0 ≤ N) (hY : 0 ≤ Y) :
    √(4 * N ^ 3 * Y) = 2 * N * √N * √Y := by
  have e : 4 * N ^ 3 * Y = (2 * N) ^ 2 * (N * Y) := by ring
  rw [e, be_sqrt_sq_mul _ _ (by linarith) (mul_nonneg hN hY), Real.sqrt_mul hN]
  ring

theorem be_hE1 (N : ℝ) (hN : 1 ≤ N) : (N ^ 2)⁻¹ * (N * √N) = 1 / √N := by
  have hN0 : 0 < N := by linarith
  have hr : √N ^ 2 = N := Real.sq_sqrt hN0.le
  have hsN : 0 < √N := Real.sqrt_pos.mpr hN0
  generalize √N = s at hr hsN ⊢
  subst hr
  field_simp

/-- Short-range `L¹` term: `(N²)⁻¹ √(4N³ · 2Cg²(B/δ+4Ce²)) ≤ 2√(2Cg²(B+4Ce²)) · (1/√N)(1/√δ)`. -/
theorem be_tA2 (N δ B Ce Cg : ℝ) (hN : 1 ≤ N) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hB : 0 ≤ B) :
    (N ^ 2)⁻¹ * √(4 * N ^ 3 * (2 * Cg ^ 2 * (B / δ + 4 * Ce ^ 2)))
      ≤ 2 * √(2 * Cg ^ 2 * (B + 4 * Ce ^ 2)) * (1 / √N * (1 / √δ)) := by
  have hN0 : 0 < N := by linarith
  have hY0 : 0 ≤ 2 * Cg ^ 2 * (B / δ + 4 * Ce ^ 2) :=
    mul_nonneg (by positivity) (add_nonneg (div_nonneg hB hδ.le) (by positivity))
  have hY'0 : 0 ≤ 2 * Cg ^ 2 * (B + 4 * Ce ^ 2) :=
    mul_nonneg (by positivity) (add_nonneg hB (by positivity))
  have hk : 4 * Ce ^ 2 ≤ 4 * Ce ^ 2 / δ := by
    rw [le_div_iff₀ hδ]
    nlinarith [sq_nonneg Ce, mul_nonneg (sq_nonneg Ce) (by nlinarith : (0:ℝ) ≤ 1 - δ)]
  have hle : 2 * Cg ^ 2 * (B / δ + 4 * Ce ^ 2) ≤ 2 * Cg ^ 2 * (B + 4 * Ce ^ 2) / (√δ) ^ 2 := by
    rw [Real.sq_sqrt hδ.le]
    have h1 : B / δ + 4 * Ce ^ 2 ≤ B / δ + 4 * Ce ^ 2 / δ := by linarith
    have h2 : 2 * Cg ^ 2 * (B / δ + 4 * Ce ^ 2 / δ) = 2 * Cg ^ 2 * (B + 4 * Ce ^ 2) / δ := by
      field_simp
    calc 2 * Cg ^ 2 * (B / δ + 4 * Ce ^ 2) ≤ 2 * Cg ^ 2 * (B / δ + 4 * Ce ^ 2 / δ) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * Cg ^ 2 * (B + 4 * Ce ^ 2) / δ := h2
  have hsY := be_sqrt_le_div _ _ (√δ) hY'0 (Real.sqrt_pos.mpr hδ) hle
  rw [be_sqrt_cube4 N _ hN0.le hY0]
  have e : (N ^ 2)⁻¹ * (2 * N * √N * √(2 * Cg ^ 2 * (B / δ + 4 * Ce ^ 2)))
      = (N ^ 2)⁻¹ * (2 * (N * √N)) * √(2 * Cg ^ 2 * (B / δ + 4 * Ce ^ 2)) := by ring
  rw [e, show (N ^ 2)⁻¹ * (2 * (N * √N)) = 2 * (1 / √N) by
    rw [show (N ^ 2)⁻¹ * (2 * (N * √N)) = 2 * ((N ^ 2)⁻¹ * (N * √N)) by ring, be_hE1 N hN]]
  have hnn : 0 ≤ 2 * (1 / √N) := by
    have : 0 ≤ 1 / √N := one_div_nonneg.mpr (Real.sqrt_nonneg _)
    linarith
  calc 2 * (1 / √N) * √(2 * Cg ^ 2 * (B / δ + 4 * Ce ^ 2))
      ≤ 2 * (1 / √N) * (√(2 * Cg ^ 2 * (B + 4 * Ce ^ 2)) * (1 / √δ)) :=
        mul_le_mul_of_nonneg_left hsY hnn
    _ = 2 * √(2 * Cg ^ 2 * (B + 4 * Ce ^ 2)) * (1 / √N * (1 / √δ)) := by ring

/-- Long-range triple term: `(N²)⁻¹ √(6N³·16Cg²(B/δ)) ≤ √(96Cg²B) · (1/√N)(1/√δ)`. -/
theorem be_tA4 (N δ B Cg : ℝ) (hN : 1 ≤ N) (hδ : 0 < δ) (hB : 0 ≤ B) :
    (N ^ 2)⁻¹ * √(6 * N ^ 3 * (16 * Cg ^ 2 * (B / δ)))
      ≤ √(96 * Cg ^ 2 * B) * (1 / √N * (1 / √δ)) := by
  have hN0 : 0 < N := by linarith
  have hY : 6 * N ^ 3 * (16 * Cg ^ 2 * (B / δ)) = (N * √N) ^ 2 * (96 * Cg ^ 2 * B / δ) := by
    rw [mul_pow, Real.sq_sqrt hN0.le]; ring
  have hX : 0 ≤ 96 * Cg ^ 2 * B / δ := div_nonneg (mul_nonneg (by positivity) hB) hδ.le
  have hle : 96 * Cg ^ 2 * B / δ ≤ 96 * Cg ^ 2 * B / (√δ) ^ 2 := by
    rw [Real.sq_sqrt hδ.le]
  have hsY := be_sqrt_le_div _ _ (√δ) (mul_nonneg (by positivity) hB) (Real.sqrt_pos.mpr hδ) hle
  rw [hY, be_sqrt_sq_mul _ _ (mul_nonneg hN0.le (Real.sqrt_nonneg _)) hX]
  have e : (N ^ 2)⁻¹ * (N * √N * √(96 * Cg ^ 2 * B / δ))
      = ((N ^ 2)⁻¹ * (N * √N)) * √(96 * Cg ^ 2 * B / δ) := by ring
  rw [e, be_hE1 N hN]
  have hnn : 0 ≤ 1 / √N := one_div_nonneg.mpr (Real.sqrt_nonneg _)
  calc 1 / √N * √(96 * Cg ^ 2 * B / δ) ≤ 1 / √N * (√(96 * Cg ^ 2 * B) * (1 / √δ)) :=
        mul_le_mul_of_nonneg_left hsY hnn
    _ = √(96 * Cg ^ 2 * B) * (1 / √N * (1 / √δ)) := by ring

end RieszChaos.Proofs
