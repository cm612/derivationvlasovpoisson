module

public import ChaosF.Final.Proofs.TrjLgA1

/-! # Part F, `trj_large`: the numerics of the error terms (prefix `lga_`)

With `q = N^{1/8}` (so `N = q⁸`, `√N = q⁴`) and `p = N^{0.100315} ∈ [1, q]`, every error term of `trp_mean`
at radius `ρ ≥ N^{-1/2}` (i.e. `1 ≤ ρ√N`) is at most a constant times `N² ρ³`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set
open scoped ENNReal

lemma lga_q_facts (N : ℕ) (hN : 2 ≤ N) :
    ∃ q : ℝ, 1 ≤ q ∧ (N : ℝ) = q ^ 8 ∧ Real.sqrt N = q ^ 4 ∧
      1 ≤ likelihoodScale N ∧ likelihoodScale N ≤ q := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  refine ⟨(N : ℝ) ^ ((1 : ℝ) / 8), Real.one_le_rpow hN1 (by norm_num), ?_, ?_, ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  · unfold likelihoodScale eta; exact Real.one_le_rpow hN1 (by norm_num)
  · unfold likelihoodScale eta
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)

/-- The error terms of `trp_mean`, at a radius `ρ ≥ N^{-1/2}`, are `≤ C₂ N² ρ³`. -/
lemma lga_err (Ct C₁ Dm Db : ℝ) (hCt : 0 ≤ Ct) (hC₁ : 0 < C₁) (hDm : 0 ≤ Dm) (hDb : 0 ≤ Db) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ N : ℕ, 2 ≤ N → ∀ ρ B M β : ℝ, 1 ≤ ρ * Real.sqrt N →
      B = C₁ * likelihoodScale N → M = Dm * B * ρ ^ 3 → β = Db * ρ ^ 3 →
      (N : ℝ) ^ 2 * β + Ct * ((N : ℝ) * Real.sqrt (N * likelihoodScale N) * M +
        (N : ℝ) * (Real.sqrt (likelihoodScale N) * Real.sqrt (B * M) + likelihoodScale N * M +
          likelihoodScale N ^ (3 / 2 : ℝ) / Real.sqrt N * Real.sqrt (B * M) +
          likelihoodScale N ^ 2 / N * B)) ≤ C₂ * (N : ℝ) ^ 2 * ρ ^ 3 := by
  refine ⟨Db + Ct * (2 * Dm * C₁ + 2 * C₁ * Real.sqrt Dm + C₁) + 1, by positivity, ?_⟩
  intro N hN ρ B M β hρ hB hM hβ
  obtain ⟨q, hq1, hNq, hsq, hp1, hpq⟩ := lga_q_facts N hN
  set p := likelihoodScale N with hp
  have hρ0 : 0 ≤ ρ := by
    by_contra h
    push_neg at h
    nlinarith [Real.sqrt_nonneg (N : ℝ)]
  have hρq : 1 ≤ ρ * q ^ 4 := by rw [← hsq]; exact hρ
  have hq0 : 0 ≤ q := by linarith
  have hρ3 : 0 ≤ ρ ^ 3 := pow_nonneg hρ0 3
  have hX1 : 1 ≤ q ^ 12 * ρ ^ 3 := by
    have h := one_le_pow₀ (n := 3) hρq
    nlinarith [h]
  -- the square roots
  have hsp : Real.sqrt p ≤ p := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hp32 : p ^ (3 / 2 : ℝ) ≤ p ^ 2 := by
    have h := Real.rpow_le_rpow_of_exponent_le hp1 (show (3 / 2 : ℝ) ≤ 2 by norm_num)
    rwa [Real.rpow_two] at h
  have hBM : Real.sqrt (B * M) ≤ C₁ * Real.sqrt Dm * p * q ^ 6 * ρ ^ 3 := by
    have hX0 : 0 ≤ C₁ * Real.sqrt Dm * p * q ^ 6 * ρ ^ 3 := by
      have := Real.sqrt_nonneg Dm
      positivity
    refine Real.sqrt_le_iff.mpr ⟨hX0, ?_⟩
    have hsD := Real.sq_sqrt hDm
    have hBMeq : B * M = C₁ ^ 2 * Dm * p ^ 2 * ρ ^ 3 := by rw [hM, hB]; ring
    rw [hBMeq]
    have hpow : (C₁ * Real.sqrt Dm * p * q ^ 6 * ρ ^ 3) ^ 2 =
        C₁ ^ 2 * Dm * p ^ 2 * (q ^ 12 * ρ ^ 3) * ρ ^ 3 := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, hsD]; ring
    rw [hpow]
    have hA : 0 ≤ C₁ ^ 2 * Dm * p ^ 2 * ρ ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hX1 hA]
  have hp0 : 0 ≤ p := by linarith
  have hB0 : 0 ≤ B := by rw [hB]; exact mul_nonneg hC₁.le hp0
  have hM0 : 0 ≤ M := by rw [hM]; exact mul_nonneg (mul_nonneg hDm hB0) hρ3
  have hMeq : M = Dm * C₁ * p * ρ ^ 3 := by rw [hM, hB]; ring
  have hs0 : 0 ≤ Real.sqrt p := Real.sqrt_nonneg p
  have hw0 : 0 ≤ Real.sqrt (B * M) := Real.sqrt_nonneg _
  have hsqNp : Real.sqrt (N * p) = q ^ 4 * Real.sqrt p := by
    rw [Real.sqrt_mul (Nat.cast_nonneg N) p, hsq]
  have hdiv : (N : ℝ) * (p ^ (3 / 2 : ℝ) / Real.sqrt N * Real.sqrt (B * M)) =
      q ^ 4 * p ^ (3 / 2 : ℝ) * Real.sqrt (B * M) := by
    rw [hsq, hNq]; field_simp
  have hdiv2 : (N : ℝ) * (p ^ 2 / N * B) = p ^ 2 * B := by
    have hN0 : (N : ℝ) ≠ 0 := by rw [hNq]; positivity
    field_simp
  rw [hsqNp]
  simp only [mul_add]
  rw [hdiv, hdiv2, hNq]
  have hu0 : 0 ≤ p ^ (3 / 2 : ℝ) := Real.rpow_nonneg hp0 _
  generalize Real.sqrt p = s at *
  generalize Real.sqrt (B * M) = w at *
  generalize p ^ (3 / 2 : ℝ) = u at *
  have hup : u ≤ p ^ 2 := hp32
  have hX3 : q ^ 3 ≤ q ^ 16 * ρ ^ 3 := by
    have h4 : q ^ 3 ≤ q ^ 4 := pow_le_pow_right₀ hq1 (by norm_num)
    calc q ^ 3 ≤ q ^ 4 := h4
      _ ≤ q ^ 4 * (q ^ 12 * ρ ^ 3) := le_mul_of_one_le_right (by positivity) hX1
      _ = q ^ 16 * ρ ^ 3 := by ring
  have hXnn : 0 ≤ q ^ 16 * ρ ^ 3 := by positivity
  have hp2q : p ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ hp0 hpq 2
  have hp3q : p ^ 3 ≤ q ^ 3 := pow_le_pow_left₀ hp0 hpq 3
  have A1 : q ^ 8 * (q ^ 4 * s) * M ≤ Dm * C₁ * (q ^ 16 * ρ ^ 3) := by
    have a1 : q ^ 8 * (q ^ 4 * s) * M ≤ q ^ 8 * (q ^ 4 * p) * M := by gcongr
    have a2 : q ^ 8 * (q ^ 4 * p) * M = Dm * C₁ * (q ^ 12 * p ^ 2 * ρ ^ 3) := by rw [hMeq]; ring
    have a3 : Dm * C₁ * (q ^ 12 * p ^ 2 * ρ ^ 3) ≤ Dm * C₁ * (q ^ 16 * ρ ^ 3) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hDm hC₁.le)
      have : p ^ 2 ≤ q ^ 4 := by
        have h1 := pow_le_pow_left₀ hp0 hpq 2
        have h2 : q ^ 2 ≤ q ^ 4 := pow_le_pow_right₀ hq1 (by norm_num)
        linarith
      calc q ^ 12 * p ^ 2 * ρ ^ 3 ≤ q ^ 12 * q ^ 4 * ρ ^ 3 := by gcongr
        _ = q ^ 16 * ρ ^ 3 := by ring
    linarith
  have A2 : q ^ 8 * (s * w) ≤ C₁ * Real.sqrt Dm * (q ^ 16 * ρ ^ 3) := by
    have a1 : q ^ 8 * (s * w) ≤ q ^ 8 * (p * (C₁ * Real.sqrt Dm * p * q ^ 6 * ρ ^ 3)) := by
      gcongr
    have a2 : q ^ 8 * (p * (C₁ * Real.sqrt Dm * p * q ^ 6 * ρ ^ 3)) =
        C₁ * Real.sqrt Dm * (q ^ 14 * p ^ 2 * ρ ^ 3) := by ring
    have a3 : C₁ * Real.sqrt Dm * (q ^ 14 * p ^ 2 * ρ ^ 3) ≤ C₁ * Real.sqrt Dm * (q ^ 16 * ρ ^ 3) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC₁.le (Real.sqrt_nonneg _))
      calc q ^ 14 * p ^ 2 * ρ ^ 3 ≤ q ^ 14 * q ^ 2 * ρ ^ 3 := by gcongr
        _ = q ^ 16 * ρ ^ 3 := by ring
    linarith
  have A3 : q ^ 8 * (p * M) ≤ Dm * C₁ * (q ^ 16 * ρ ^ 3) := by
    have a2 : q ^ 8 * (p * M) = Dm * C₁ * (q ^ 8 * p ^ 2 * ρ ^ 3) := by rw [hMeq]; ring
    have a3 : Dm * C₁ * (q ^ 8 * p ^ 2 * ρ ^ 3) ≤ Dm * C₁ * (q ^ 16 * ρ ^ 3) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hDm hC₁.le)
      calc q ^ 8 * p ^ 2 * ρ ^ 3 ≤ q ^ 8 * q ^ 2 * ρ ^ 3 := by gcongr
        _ = q ^ 10 * ρ ^ 3 := by ring
        _ ≤ q ^ 16 * ρ ^ 3 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq1 (by norm_num)) hρ3
    linarith
  have A4 : q ^ 4 * u * w ≤ C₁ * Real.sqrt Dm * (q ^ 16 * ρ ^ 3) := by
    have a1 : q ^ 4 * u * w ≤ q ^ 4 * p ^ 2 * (C₁ * Real.sqrt Dm * p * q ^ 6 * ρ ^ 3) := by
      gcongr
    have a2 : q ^ 4 * p ^ 2 * (C₁ * Real.sqrt Dm * p * q ^ 6 * ρ ^ 3) =
        C₁ * Real.sqrt Dm * (q ^ 10 * p ^ 3 * ρ ^ 3) := by ring
    have a3 : C₁ * Real.sqrt Dm * (q ^ 10 * p ^ 3 * ρ ^ 3) ≤ C₁ * Real.sqrt Dm * (q ^ 16 * ρ ^ 3) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC₁.le (Real.sqrt_nonneg _))
      calc q ^ 10 * p ^ 3 * ρ ^ 3 ≤ q ^ 10 * q ^ 3 * ρ ^ 3 := by gcongr
        _ = q ^ 13 * ρ ^ 3 := by ring
        _ ≤ q ^ 16 * ρ ^ 3 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq1 (by norm_num)) hρ3
    linarith
  have A5 : p ^ 2 * B ≤ C₁ * (q ^ 16 * ρ ^ 3) := by
    have a1 : p ^ 2 * B = C₁ * p ^ 3 := by rw [hB]; ring
    rw [a1]
    apply mul_le_mul_of_nonneg_left _ hC₁.le
    linarith
  have hinner : q ^ 8 * (q ^ 4 * s) * M + (q ^ 8 * (s * w) + q ^ 8 * (p * M) + q ^ 4 * u * w + p ^ 2 * B)
      ≤ (2 * Dm * C₁ + 2 * C₁ * Real.sqrt Dm + C₁) * (q ^ 16 * ρ ^ 3) := by
    linarith [A1, A2, A3, A4, A5]
  have hmul := mul_le_mul_of_nonneg_left hinner hCt
  rw [hβ]
  linarith [hmul, hXnn]

end ChaosF.Proofs
