module

public import RieszChaos.Soft.ExactCoulombDefs
public import RieszChaos.ProofsB.M2TruncatedL2Reduction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

namespace RieszChaos.ProofsB.E4Inc

open RieszChaos RieszChaos.ProofsB

private lemma natCast_pos {N : ℕ} (hN : 0 < N) : (0 : ℝ) < (N : ℝ) := by
  exact_mod_cast hN

private lemma natCast_one_le {N : ℕ} (hN : 1 ≤ N) : (1 : ℝ) ≤ (N : ℝ) := by
  exact_mod_cast hN

/-- `exactCoulombErrorFactor` in the factored form isolating the truncation
scale `a^{-1/2}` and the two `d`-powers. -/
theorem exactCoulombErrorFactor_eq_arith (σ : ℝ) (N : ℕ) :
    exactCoulombErrorFactor σ N =
      (exactTruncationScale N) ^ (-(1 / 2 : ℝ)) *
        ((N : ℝ) ^ (-(1 / 2 : ℝ)) * (softCutoffScale σ N) ^ (-1 : ℝ) +
          (N : ℝ) ^ (-1 : ℝ) * (softCutoffScale σ N) ^ (-3 : ℝ)) := by
  unfold exactCoulombErrorFactor
  ring

lemma exactTruncationScale_eq_rpow (N : ℕ) :
    exactTruncationScale N = (N : ℝ) ^ (-(2 / 3 : ℝ)) := rfl

lemma softCutoffScale_eq_rpow (σ : ℝ) (N : ℕ) :
    softCutoffScale σ N = (N : ℝ) ^ (-σ) := rfl

lemma exactTruncationScale_le_one {N : ℕ} (hN : 1 ≤ N) :
    exactTruncationScale N ≤ 1 := by
  unfold exactTruncationScale
  have h := Real.rpow_le_rpow_of_exponent_le (natCast_one_le hN)
    (show -(2 / 3 : ℝ) ≤ 0 by norm_num)
  simpa [Real.rpow_zero] using h

lemma softCutoffScale_le_one_of_pos {σ : ℝ} (hσ : 0 < σ) {N : ℕ} (hN : 1 ≤ N) :
    softCutoffScale σ N ≤ 1 := by
  unfold softCutoffScale
  have h := Real.rpow_le_rpow_of_exponent_le (natCast_one_le hN)
    (show -σ ≤ 0 by linarith)
  simpa [Real.rpow_zero] using h

lemma exactTruncationScale_le_softCutoffScale {σ : ℝ} (hσ : σ ≤ 2 / 3)
    {N : ℕ} (hN : 1 ≤ N) :
    exactTruncationScale N ≤ softCutoffScale σ N := by
  unfold exactTruncationScale softCutoffScale
  apply Real.rpow_le_rpow_of_exponent_le (natCast_one_le hN)
  linarith

lemma softCutoffScale_inv_eq_rpow {σ : ℝ} {N : ℕ} (hN : 0 < N) :
    (softCutoffScale σ N)⁻¹ = (N : ℝ) ^ σ := by
  unfold softCutoffScale
  rw [Real.rpow_neg (Nat.cast_nonneg N) σ, inv_inv]

lemma exactTruncationScale_rpow_neg_half {N : ℕ} (hN : 0 < N) :
    (exactTruncationScale N) ^ (-(1 / 2 : ℝ)) = (N : ℝ) ^ (1 / 3 : ℝ) := by
  unfold exactTruncationScale
  rw [← Real.rpow_mul (Nat.cast_nonneg N)]
  congr 1
  norm_num

lemma softCutoffScale_rpow_neg_one {σ : ℝ} {N : ℕ} (hN : 0 < N) :
    (softCutoffScale σ N) ^ (-1 : ℝ) = (N : ℝ) ^ σ := by
  unfold softCutoffScale
  rw [← Real.rpow_mul (Nat.cast_nonneg N)]
  congr 1
  ring

lemma softCutoffScale_rpow_neg_three {σ : ℝ} {N : ℕ} (hN : 0 < N) :
    (softCutoffScale σ N) ^ (-3 : ℝ) = (N : ℝ) ^ (3 * σ) := by
  unfold softCutoffScale
  rw [← Real.rpow_mul (Nat.cast_nonneg N)]
  congr 1
  ring

lemma exactTruncationScale_rpow_neg_two {N : ℕ} (hN : 0 < N) :
    (exactTruncationScale N) ^ (-2 : ℝ) = (N : ℝ) ^ (4 / 3 : ℝ) := by
  unfold exactTruncationScale
  rw [← Real.rpow_mul (Nat.cast_nonneg N)]
  congr 1
  norm_num

/-- The first summand of `exactCoulombErrorFactor` is
`N^{-1/6 + σ}`. -/
theorem firstTerm_eq_rpow (σ : ℝ) {N : ℕ} (hN : 0 < N) :
    (N : ℝ) ^ (-(1 / 2 : ℝ)) * (softCutoffScale σ N) ^ (-1 : ℝ) *
        (exactTruncationScale N) ^ (-(1 / 2 : ℝ)) =
      (N : ℝ) ^ (-(1 / 6 : ℝ) + σ) := by
  have hx : (0 : ℝ) < (N : ℝ) := natCast_pos hN
  rw [softCutoffScale_rpow_neg_one hN, exactTruncationScale_rpow_neg_half hN]
  rw [← Real.rpow_add hx, ← Real.rpow_add hx]
  congr 1
  ring

/-- The second summand of `exactCoulombErrorFactor` is
`N^{-2/3 + 3σ}`. -/
theorem secondTerm_eq_rpow (σ : ℝ) {N : ℕ} (hN : 0 < N) :
    (N : ℝ) ^ (-1 : ℝ) * (softCutoffScale σ N) ^ (-3 : ℝ) *
        (exactTruncationScale N) ^ (-(1 / 2 : ℝ)) =
      (N : ℝ) ^ (-(2 / 3 : ℝ) + 3 * σ) := by
  have hx : (0 : ℝ) < (N : ℝ) := natCast_pos hN
  rw [softCutoffScale_rpow_neg_three hN, exactTruncationScale_rpow_neg_half hN]
  rw [← Real.rpow_add hx, ← Real.rpow_add hx]
  congr 1
  ring

theorem exactCoulombErrorFactor_eq_rpow_sum (σ : ℝ) {N : ℕ} (hN : 0 < N) :
    exactCoulombErrorFactor σ N =
      (N : ℝ) ^ (-(1 / 6 : ℝ) + σ) + (N : ℝ) ^ (-(2 / 3 : ℝ) + 3 * σ) := by
  unfold exactCoulombErrorFactor
  rw [firstTerm_eq_rpow σ hN, secondTerm_eq_rpow σ hN]

theorem exactCoulombErrorFactor_pos {σ : ℝ} {N : ℕ} (hN : 0 < N) :
    0 < exactCoulombErrorFactor σ N := by
  have hx : (0 : ℝ) < (N : ℝ) := natCast_pos hN
  rw [exactCoulombErrorFactor_eq_rpow_sum σ hN]
  have h1 := Real.rpow_pos_of_pos hx (-(1 / 6 : ℝ) + σ)
  have h2 := Real.rpow_pos_of_pos hx (-(2 / 3 : ℝ) + 3 * σ)
  linarith

/-- For the frozen exponent range `0 < σ < 1/6`, the `d⁻³` summand is
bounded by the `d⁻¹` summand. -/
theorem secondTerm_le_firstTerm {σ : ℝ} (hσ0 : 0 < σ) (hσ : σ < 1 / 6)
    {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) ^ (-(2 / 3 : ℝ) + 3 * σ) ≤ (N : ℝ) ^ (-(1 / 6 : ℝ) + σ) := by
  apply Real.rpow_le_rpow_of_exponent_le (natCast_one_le hN)
  linarith

theorem exactCoulombErrorFactor_le_two_firstTerm {σ : ℝ}
    (hσ0 : 0 < σ) (hσ : σ < 1 / 6) {N : ℕ} (hN : 1 ≤ N) :
    exactCoulombErrorFactor σ N ≤ 2 * (N : ℝ) ^ (-(1 / 6 : ℝ) + σ) := by
  have hNpos : 0 < N := by omega
  rw [exactCoulombErrorFactor_eq_rpow_sum σ hNpos]
  have h2 := secondTerm_le_firstTerm hσ0 hσ hN
  linarith

/-- The `d⁻¹ a⁻¹ᐟ²` coefficient produced by a triple estimate without an
`N⁻¹ᐟ²` orthogonality factor is exactly `√N` times the first target
coefficient. -/
theorem tripleCoeff_eq_sqrtN_mul_firstCoeff (σ : ℝ) {N : ℕ} (hN : 0 < N) :
    (softCutoffScale σ N) ^ (-1 : ℝ) * (exactTruncationScale N) ^ (-(1 / 2 : ℝ)) =
      (N : ℝ) ^ (1 / 2 : ℝ) *
        ((N : ℝ) ^ (-(1 / 2 : ℝ)) * (softCutoffScale σ N) ^ (-1 : ℝ) *
          (exactTruncationScale N) ^ (-(1 / 2 : ℝ))) := by
  have hx : (0 : ℝ) < (N : ℝ) := natCast_pos hN
  have hcoeff : (softCutoffScale σ N) ^ (-1 : ℝ) *
      (exactTruncationScale N) ^ (-(1 / 2 : ℝ)) =
        (N : ℝ) ^ (σ + 1 / 3 : ℝ) := by
    rw [softCutoffScale_rpow_neg_one hN, exactTruncationScale_rpow_neg_half hN]
    rw [← Real.rpow_add hx]
  rw [hcoeff, firstTerm_eq_rpow σ hN]
  rw [← Real.rpow_add hx]
  congr 1
  ring

/-- The repeated-pair residual coefficient `N⁻¹ a⁻² d⁻¹` is
`N^{1-2σ}` times the second target coefficient `N⁻¹ d⁻³ a⁻¹ᐟ²`. -/
theorem residualCoeff_eq_power_mul_secondCoeff (σ : ℝ) {N : ℕ} (hN : 0 < N) :
    (N : ℝ) ^ (-1 : ℝ) * (exactTruncationScale N) ^ (-2 : ℝ) *
        (softCutoffScale σ N) ^ (-1 : ℝ) =
      (N : ℝ) ^ (1 - 2 * σ : ℝ) *
        ((N : ℝ) ^ (-1 : ℝ) * (softCutoffScale σ N) ^ (-3 : ℝ) *
          (exactTruncationScale N) ^ (-(1 / 2 : ℝ))) := by
  have hx : (0 : ℝ) < (N : ℝ) := natCast_pos hN
  have hlhs : (N : ℝ) ^ (-1 : ℝ) * (exactTruncationScale N) ^ (-2 : ℝ) *
      (softCutoffScale σ N) ^ (-1 : ℝ) = (N : ℝ) ^ (1 / 3 + σ : ℝ) := by
    rw [exactTruncationScale_rpow_neg_two hN, softCutoffScale_rpow_neg_one hN]
    rw [← Real.rpow_add hx, ← Real.rpow_add hx]
    congr 1
    ring
  have hsecond : (N : ℝ) ^ (-1 : ℝ) * (softCutoffScale σ N) ^ (-3 : ℝ) *
      (exactTruncationScale N) ^ (-(1 / 2 : ℝ)) =
        (N : ℝ) ^ (-(2 / 3 : ℝ) + 3 * σ) := by
    rw [secondTerm_eq_rpow σ hN]
  rw [hlhs, hsecond, ← Real.rpow_add hx]
  congr 1
  ring

/-- The field-kernel coefficient `a⁻² d⁻¹` is `N^{4/3+σ}`, hence
`N^{3/2}` times the first target coefficient. -/
theorem fieldCoeff_eq_power_mul_firstCoeff (σ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    (exactTruncationScale N) ^ (-2 : ℝ) * (softCutoffScale σ N) ^ (-1 : ℝ) =
      (N : ℝ) ^ (3 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 6 : ℝ) + σ) := by
  have hNpos : 0 < N := by omega
  have hx : (0 : ℝ) < (N : ℝ) := natCast_pos hNpos
  have hlhs : (exactTruncationScale N) ^ (-2 : ℝ) *
      (softCutoffScale σ N) ^ (-1 : ℝ) = (N : ℝ) ^ (4 / 3 + σ : ℝ) := by
    rw [exactTruncationScale_rpow_neg_two hNpos, softCutoffScale_rpow_neg_one hNpos]
    rw [← Real.rpow_add hx]
  rw [hlhs, ← Real.rpow_add hx]
  congr 1
  ring

/-- The pairing-leftover power `N⁻¹ a⁻¹ᐟ²` equals `N^{-2/3}`. -/
theorem pairingLeftoverCoeff_eq_rpow (σ : ℝ) {N : ℕ} (hN : 0 < N) :
    (N : ℝ) ^ (-1 : ℝ) * (exactTruncationScale N) ^ (-(1 / 2 : ℝ)) =
      (N : ℝ) ^ (-(2 / 3 : ℝ)) := by
  have hx : (0 : ℝ) < (N : ℝ) := natCast_pos hN
  rw [exactTruncationScale_rpow_neg_half hN, ← Real.rpow_add hx]
  congr 1
  norm_num

/-- The pairing-leftover power is dominated by the first target
coefficient. -/
theorem pairingLeftoverCoeff_le_firstCoeff (σ : ℝ) (hσ0 : 0 < σ)
    {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) ^ (-(2 / 3 : ℝ)) ≤ (N : ℝ) ^ (-(1 / 6 : ℝ) + σ) := by
  apply Real.rpow_le_rpow_of_exponent_le (natCast_one_le hN)
  linarith

/-- The row bound coefficient `d⁻¹ᐟ²` is `N^{1/6 - σ/2}` times the
first target coefficient. -/
theorem rowCoeff_eq_power_mul_firstCoeff (σ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    (softCutoffScale σ N) ^ (-(1 / 2 : ℝ)) =
      (N : ℝ) ^ (1 / 6 - σ / 2 : ℝ) * (N : ℝ) ^ (-(1 / 6 : ℝ) + σ) := by
  have hNpos : 0 < N := by omega
  have hx : (0 : ℝ) < (N : ℝ) := natCast_pos hNpos
  have hlhs : (softCutoffScale σ N) ^ (-(1 / 2 : ℝ)) = (N : ℝ) ^ (σ / 2 : ℝ) := by
    unfold softCutoffScale
    rw [← Real.rpow_mul (Nat.cast_nonneg N)]
    congr 1
    ring
  rw [hlhs, ← Real.rpow_add hx]
  congr 1
  ring

/-- For every positive power `α`, a fixed power of `N` absorbs the square
root of `1 + σ log N`. -/
theorem log_sqrt_absorbed {σ : ℝ} (hσ : 0 < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N →
      Real.sqrt (1 + σ * Real.log (N : ℝ)) *
          (N : ℝ) ^ (-(1 / 2 + σ) : ℝ) ≤ C := by
  refine ⟨Real.sqrt (1 + 2 * σ), Real.sqrt_nonneg _, ?_⟩
  intro N hN
  have hNpos : 0 < N := by omega
  have hx0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hx1 : (1 : ℝ) ≤ (N : ℝ) := natCast_one_le (by omega)
  have hlog := RieszChaos.ProofsB.log_le_two_sqrt (y := (N : ℝ)) hx1
  have hsqrt_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
    have hsq : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) := Real.sq_sqrt hx0
    have hnonneg : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
    nlinarith
  have hlin : 1 + σ * Real.log (N : ℝ) ≤ (1 + 2 * σ) * (N : ℝ) := by
    have hlogm := mul_le_mul_of_nonneg_left hlog hσ.le
    calc 1 + σ * Real.log (N : ℝ)
        ≤ 1 + σ * (2 * Real.sqrt (N : ℝ)) := by linarith
      _ = 1 + 2 * σ * Real.sqrt (N : ℝ) := by ring
      _ ≤ (N : ℝ) + 2 * σ * (N : ℝ) := by
        have h1 : (1 : ℝ) ≤ (N : ℝ) := hx1
        have h2 : 2 * σ * Real.sqrt (N : ℝ) ≤ 2 * σ * (N : ℝ) :=
          mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
        linarith
      _ = (1 + 2 * σ) * (N : ℝ) := by ring
  have hsqrt := Real.sqrt_le_sqrt hlin
  have hprod := mul_le_mul_of_nonneg_right hsqrt
    (Real.rpow_nonneg hx0 (-(1 / 2 + σ) : ℝ))
  have hsqrtsplit : Real.sqrt ((1 + 2 * σ) * (N : ℝ)) =
      Real.sqrt (1 + 2 * σ) * Real.sqrt (N : ℝ) :=
    Real.sqrt_mul (by positivity) _
  rw [hsqrtsplit] at hprod
  refine hprod.trans ?_
  have hstep : Real.sqrt (1 + 2 * σ) * Real.sqrt (N : ℝ) *
        (N : ℝ) ^ (-(1 / 2 + σ) : ℝ) ≤ Real.sqrt (1 + 2 * σ) := by
    calc Real.sqrt (1 + 2 * σ) * Real.sqrt (N : ℝ) *
          (N : ℝ) ^ (-(1 / 2 + σ) : ℝ)
        = Real.sqrt (1 + 2 * σ) *
            (Real.sqrt (N : ℝ) * (N : ℝ) ^ (-(1 / 2 + σ) : ℝ)) := by ring
      _ = Real.sqrt (1 + 2 * σ) *
            ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 2 + σ) : ℝ)) := by
          have hsqrtN : Real.sqrt (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) :=
            Real.sqrt_eq_rpow (N : ℝ)
          rw [hsqrtN]
      _ = Real.sqrt (1 + 2 * σ) * (N : ℝ) ^ (-σ : ℝ) := by
          have hadd : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 2 + σ) : ℝ) =
              (N : ℝ) ^ (1 / 2 + -(1 / 2 + σ)) := by
            rw [Real.rpow_add (natCast_pos hNpos)]
          rw [hadd]
          congr 2
          ring
      _ ≤ Real.sqrt (1 + 2 * σ) * 1 := by
          have hpow : (N : ℝ) ^ (-σ : ℝ) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
          exact mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg _)
      _ = Real.sqrt (1 + 2 * σ) := mul_one _
  exact hstep

end RieszChaos.ProofsB.E4Inc
