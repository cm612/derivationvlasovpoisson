module

public import ChaosF.Section7.Proofs.StgSrcK

/-! # Source clause, part M: the final arithmetic of the class sum (prefix `sts_`)

`sts_arith`: with `u ≥ 1` a bound for the thresholds `Λ, Λc, Λ₁, |Λ₀|` and `L ≥ 1`, the class sum
`128 L² C4 (1024 Λ² L⁸ W + G (V + 256 Λ² L² W))`, `G = sts_KD + 1`, is at most `4·10⁶ C4 u⁴ L¹² (W + V)`.
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7

/-- The conflict constant is at most `100 u² L²`. -/
theorem sts_KD_le (Λc Λ₁ Λ₀ L u : ℝ) (hu : 1 ≤ u) (hL : 1 ≤ L) (hΛc : 0 ≤ Λc) (hΛc' : Λc ≤ u)
    (hΛ₁0 : 0 ≤ Λ₁) (hΛ₁' : Λ₁ ≤ u) (hΛ₀ : |Λ₀| ≤ u) :
    sts_KD Λc Λ₁ Λ₀ L ≤ 100 * u ^ 2 * L ^ 2 := by
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have hA1 : 2 * (Λc + 1) ≤ 4 * u := by linarith
  have hA2 : 6 * Λ₁ * L ^ 2 + 1 ≤ 7 * (u * L ^ 2) := by
    have : 6 * Λ₁ * L ^ 2 ≤ 6 * (u * L ^ 2) := by
      have := mul_le_mul_of_nonneg_right hΛ₁' (by positivity : (0 : ℝ) ≤ L ^ 2)
      linarith
    have h1 : 1 ≤ u * L ^ 2 := by nlinarith
    linarith
  have hA3 : |Λ₀| + 2 ≤ 3 * u := by linarith
  have h4 : (6 * Λ₁ * L ^ 2 + 1) * (|Λ₀| + 2) ≤ (7 * (u * L ^ 2)) * (3 * u) :=
    mul_le_mul hA2 hA3 (by positivity) (by positivity)
  have h5 : u ≤ u ^ 2 * L ^ 2 := by nlinarith
  unfold sts_KD
  nlinarith

/-- The arithmetic of the class sum. -/
theorem sts_arith (C4 u L Λ Λc Λ₁ Λ₀ W V : ℝ) (hC4 : 0 ≤ C4) (hu : 1 ≤ u) (hL : 1 ≤ L)
    (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ u) (hΛc : 0 ≤ Λc) (hΛc' : Λc ≤ u) (hΛ₁0 : 0 ≤ Λ₁) (hΛ₁' : Λ₁ ≤ u)
    (hΛ₀ : |Λ₀| ≤ u) (hW : 0 ≤ W) (hV : 0 ≤ V) :
    128 * L ^ 2 * (C4 * (1024 * Λ ^ 2 * L ^ 8 * W + (sts_KD Λc Λ₁ Λ₀ L + 1) * (V + 256 * Λ ^ 2 * L ^ 2 * W))) ≤
      4000000 * C4 * u ^ 4 * L ^ 12 * (W + V) := by
  have hL0 : 0 ≤ L := by linarith
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have hL8 : L ^ 2 ≤ L ^ 8 := pow_le_pow_right₀ hL (by norm_num)
  have hL4 : L ^ 4 ≤ L ^ 8 := pow_le_pow_right₀ hL (by norm_num)
  have hL10 : L ^ 2 * L ^ 8 = L ^ 10 := by ring
  have hKD := sts_KD_le Λc Λ₁ Λ₀ L u hu hL hΛc hΛc' hΛ₁0 hΛ₁' hΛ₀
  have hKD0 : 0 ≤ sts_KD Λc Λ₁ Λ₀ L := by
    unfold sts_KD
    have : 0 ≤ 6 * Λ₁ * L ^ 2 + 1 := by positivity
    have : 0 ≤ |Λ₀| + 2 := by positivity
    have : 0 ≤ 2 * (Λc + 1) := by linarith
    positivity
  have hu2 : 1 ≤ u ^ 2 := one_le_pow₀ hu
  have hu4 : 1 ≤ u ^ 4 := one_le_pow₀ hu
  set G := sts_KD Λc Λ₁ Λ₀ L + 1 with hGdef
  have hG : G ≤ 101 * u ^ 2 * L ^ 2 := by
    have h5 : 1 ≤ u ^ 2 * L ^ 2 := by nlinarith
    linarith
  have hG0 : 0 ≤ G := by linarith
  have hΛ2 : Λ ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hΛ0 hΛ 2
  have hΛ2' : 0 ≤ Λ ^ 2 := by positivity
  -- the inner sum
  have a1 : G * (256 * Λ ^ 2 * L ^ 2 * W) ≤ 101 * u ^ 2 * L ^ 2 * (256 * Λ ^ 2 * L ^ 2 * W) :=
    mul_le_mul_of_nonneg_right hG (by positivity)
  have a2 : G * V ≤ 101 * u ^ 2 * L ^ 2 * V := mul_le_mul_of_nonneg_right hG hV
  have a3 : 1024 * Λ ^ 2 * L ^ 8 * W ≤ 1024 * u ^ 2 * L ^ 8 * W := by
    have := mul_le_mul_of_nonneg_right hΛ2 (by positivity : (0 : ℝ) ≤ 1024 * L ^ 8 * W)
    nlinarith
  have a4 : 101 * u ^ 2 * L ^ 2 * (256 * Λ ^ 2 * L ^ 2 * W) ≤ 25856 * u ^ 2 * u ^ 2 * L ^ 8 * W := by
    have h1 : Λ ^ 2 * L ^ 4 * W ≤ u ^ 2 * L ^ 8 * W := by
      have e1 : Λ ^ 2 * L ^ 4 * W ≤ u ^ 2 * L ^ 4 * W := by
        have := mul_le_mul_of_nonneg_right hΛ2 (by positivity : (0 : ℝ) ≤ L ^ 4 * W)
        nlinarith
      have e2 : u ^ 2 * L ^ 4 * W ≤ u ^ 2 * L ^ 8 * W := by
        have := mul_le_mul_of_nonneg_right hL4 (by positivity : (0 : ℝ) ≤ u ^ 2 * W)
        nlinarith
      linarith
    have : 101 * u ^ 2 * L ^ 2 * (256 * Λ ^ 2 * L ^ 2 * W) = 25856 * (Λ ^ 2 * L ^ 4 * W) * u ^ 2 := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 25856 * u ^ 2)
    nlinarith
  have inner : 1024 * Λ ^ 2 * L ^ 8 * W + G * (V + 256 * Λ ^ 2 * L ^ 2 * W) ≤
      26880 * u ^ 4 * L ^ 8 * W + 101 * u ^ 2 * L ^ 2 * V := by
    have e1 : 1024 * u ^ 2 * L ^ 8 * W + 25856 * u ^ 2 * u ^ 2 * L ^ 8 * W ≤ 26880 * u ^ 4 * L ^ 8 * W := by
      have hu24 : u ^ 2 ≤ u ^ 4 := by nlinarith
      have hLW : 0 ≤ L ^ 8 * W := by positivity
      have h1 : 1024 * u ^ 2 * (L ^ 8 * W) ≤ 1024 * u ^ 4 * (L ^ 8 * W) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu24 (by norm_num)) hLW
      nlinarith
    nlinarith
  have hC : 0 ≤ C4 := hC4
  have hfin : 128 * L ^ 2 * (C4 * (1024 * Λ ^ 2 * L ^ 8 * W + G * (V + 256 * Λ ^ 2 * L ^ 2 * W))) ≤
      128 * L ^ 2 * (C4 * (26880 * u ^ 4 * L ^ 8 * W + 101 * u ^ 2 * L ^ 2 * V)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left inner hC
  have e3 : 128 * L ^ 2 * (C4 * (26880 * u ^ 4 * L ^ 8 * W + 101 * u ^ 2 * L ^ 2 * V)) ≤
      4000000 * C4 * u ^ 4 * L ^ 12 * (W + V) := by
    have p1 : u ^ 2 * L ^ 4 ≤ u ^ 4 * L ^ 12 :=
      mul_le_mul (by nlinarith) (pow_le_pow_right₀ hL (by norm_num)) (by positivity) (by positivity)
    have p2 : L ^ 10 ≤ L ^ 12 := pow_le_pow_right₀ hL (by norm_num)
    have hC4u : 0 ≤ C4 * u ^ 4 := by positivity
    have s1 : 3440640 * C4 * u ^ 4 * L ^ 10 * W ≤ 4000000 * C4 * u ^ 4 * L ^ 12 * W := by
      have hXY : C4 * u ^ 4 * L ^ 10 ≤ C4 * u ^ 4 * L ^ 12 := mul_le_mul_of_nonneg_left p2 hC4u
      have hA : 0 ≤ C4 * u ^ 4 * L ^ 10 := by positivity
      have h2 : 3440640 * (C4 * u ^ 4 * L ^ 10) ≤ 4000000 * (C4 * u ^ 4 * L ^ 12) := by linarith
      have k1 : 3440640 * C4 * u ^ 4 * L ^ 10 * W = 3440640 * (C4 * u ^ 4 * L ^ 10) * W := by ring
      have k2 : 4000000 * C4 * u ^ 4 * L ^ 12 * W = 4000000 * (C4 * u ^ 4 * L ^ 12) * W := by ring
      rw [k1, k2]
      exact mul_le_mul_of_nonneg_right h2 hW
    have s2 : 12928 * C4 * (u ^ 2 * L ^ 4) * V ≤ 4000000 * C4 * u ^ 4 * L ^ 12 * V := by
      have hXY : C4 * (u ^ 2 * L ^ 4) ≤ C4 * (u ^ 4 * L ^ 12) := mul_le_mul_of_nonneg_left p1 hC4
      have hA : 0 ≤ C4 * (u ^ 2 * L ^ 4) := by positivity
      have h2 : 12928 * (C4 * (u ^ 2 * L ^ 4)) ≤ 4000000 * (C4 * (u ^ 4 * L ^ 12)) := by linarith
      have k1 : 12928 * C4 * (u ^ 2 * L ^ 4) * V = 12928 * (C4 * (u ^ 2 * L ^ 4)) * V := by ring
      have k2 : 4000000 * C4 * u ^ 4 * L ^ 12 * V = 4000000 * (C4 * (u ^ 4 * L ^ 12)) * V := by ring
      rw [k1, k2]
      exact mul_le_mul_of_nonneg_right h2 hV
    have hsplit : 4000000 * C4 * u ^ 4 * L ^ 12 * (W + V) =
        4000000 * C4 * u ^ 4 * L ^ 12 * W + 4000000 * C4 * u ^ 4 * L ^ 12 * V := by ring
    have ex : 128 * L ^ 2 * (C4 * (26880 * u ^ 4 * L ^ 8 * W + 101 * u ^ 2 * L ^ 2 * V)) =
        3440640 * C4 * u ^ 4 * L ^ 10 * W + 12928 * C4 * (u ^ 2 * L ^ 4) * V := by ring
    rw [hsplit, ex]
    linarith
  exact hfin.trans e3

end ChaosF.Proofs
