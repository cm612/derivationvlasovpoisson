module

public import RieszChaos.Estimates.MidScaleCoulomb

@[expose] public section

open Filter MeasureTheory
open scoped Topology InnerProduct InnerProductSpace

namespace RieszChaos
/-! ## Uniform thresholds for the explicit shell families -/

lemma sub_mid0First_bound_uniform :
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000 : ℝ), mid0First (expScalesSubcritical z) N ≤ 2 * (N : ℝ) ^ (-midDelta) := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro z hz
  simp only [mid0First, mid0First, mid0Second, mid1First, mid1Second, mid2First, mid2Second,
      mid3, midU, midG, midD, midM1, midM2, midC1, midC2, midX, midKappa,
    expScalesSubcritical, expScales, midSubXi, midSubC, midSubB, midSubL, midSubE, midSubNu, midDelta]
  have hmul : ∀ p q : ℝ, lengthScale p N * lengthScale q N = lengthScale (p + q) N :=
    fun p q => lengthScale_mul p q hN
  have hdiv : ∀ p q : ℝ, lengthScale p N / lengthScale q N = lengthScale (p - q) N :=
    fun p q => lengthScale_div p q hN
  have hrpow : ∀ p r : ℝ, lengthScale p N ^ r = lengthScale (p * r) N :=
    fun p r => lengthScale_rpow' p r
  have hnatpow : ∀ p : ℝ, ∀ n : ℕ, lengthScale p N ^ n = lengthScale (p * (n:ℝ)) N :=
    fun p n => lengthScale_natPow' p n
  have hsqrt : ∀ p : ℝ, Real.sqrt (lengthScale p N) = lengthScale (p/2) N :=
    fun p => lengthScale_sqrt' p
  have hsqrtN : Real.sqrt (N : ℝ) = lengthScale (-(1 : ℝ)/2) N := lengthScale_sqrtN'
  have hinv : ∀ p : ℝ, (lengthScale p N)⁻¹ = lengthScale (-p) N :=
    fun p => lengthScale_inv' p
  have hNscale : (N : ℝ) = lengthScale (-1) N := by unfold lengthScale; simp
  simp only [add_div, add_mul, mul_add, mul_assoc, add_assoc, mul_eq_sum1, mul_eq_sum2,
    mul_eq_sum3, mul_eq_sum4, mul_eq_sum7, hdiv, hmul, hrpow, hnatpow, hsqrt, hsqrtN,
    hNscale, hinv, mul_one, one_mul]
  repeat' apply add_le_add
  all_goals
    apply lengthScale_le_lengthScale_of_le (N := N) (hN := hN)
    ring_nf
    linarith [hz.1, hz.2]



lemma sub_mid1First_bound_uniform :
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000 : ℝ), mid1First (expScalesSubcritical z) N ≤ 2 * (N : ℝ) ^ (-midDelta) * (expScalesSubcritical z).H N := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro z hz
  simp only [mid1First, mid0First, mid0Second, mid1First, mid1Second, mid2First, mid2Second,
      mid3, midU, midG, midD, midM1, midM2, midC1, midC2, midX, midKappa,
    expScalesSubcritical, expScales, midSubXi, midSubC, midSubB, midSubL, midSubE, midSubNu, midDelta]
  have hmul : ∀ p q : ℝ, lengthScale p N * lengthScale q N = lengthScale (p + q) N :=
    fun p q => lengthScale_mul p q hN
  have hdiv : ∀ p q : ℝ, lengthScale p N / lengthScale q N = lengthScale (p - q) N :=
    fun p q => lengthScale_div p q hN
  have hrpow : ∀ p r : ℝ, lengthScale p N ^ r = lengthScale (p * r) N :=
    fun p r => lengthScale_rpow' p r
  have hnatpow : ∀ p : ℝ, ∀ n : ℕ, lengthScale p N ^ n = lengthScale (p * (n:ℝ)) N :=
    fun p n => lengthScale_natPow' p n
  have hsqrt : ∀ p : ℝ, Real.sqrt (lengthScale p N) = lengthScale (p/2) N :=
    fun p => lengthScale_sqrt' p
  have hsqrtN : Real.sqrt (N : ℝ) = lengthScale (-(1 : ℝ)/2) N := lengthScale_sqrtN'
  have hinv : ∀ p : ℝ, (lengthScale p N)⁻¹ = lengthScale (-p) N :=
    fun p => lengthScale_inv' p
  have hNscale : (N : ℝ) = lengthScale (-1) N := by unfold lengthScale; simp
  simp only [add_div, add_mul, mul_add, mul_assoc, add_assoc, mul_eq_sum1, mul_eq_sum2,
    mul_eq_sum3, mul_eq_sum4, mul_eq_sum7, hdiv, hmul, hrpow, hnatpow, hsqrt, hsqrtN,
    hNscale, hinv, mul_one, one_mul]
  repeat' apply add_le_add
  all_goals
    apply lengthScale_le_lengthScale_of_le (N := N) (hN := hN)
    ring_nf
    linarith [hz.1, hz.2]



lemma sub_mid1Second_bound_uniform :
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000 : ℝ), mid1Second (expScalesSubcritical z) N ≤ 1 * (N : ℝ) ^ (-midDelta) * (expScalesSubcritical z).H N := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro z hz
  simp only [mid1Second, mid0First, mid0Second, mid1First, mid1Second, mid2First, mid2Second,
      mid3, midU, midG, midD, midM1, midM2, midC1, midC2, midX, midKappa,
    expScalesSubcritical, expScales, midSubXi, midSubC, midSubB, midSubL, midSubE, midSubNu, midDelta]
  have hmul : ∀ p q : ℝ, lengthScale p N * lengthScale q N = lengthScale (p + q) N :=
    fun p q => lengthScale_mul p q hN
  have hdiv : ∀ p q : ℝ, lengthScale p N / lengthScale q N = lengthScale (p - q) N :=
    fun p q => lengthScale_div p q hN
  have hrpow : ∀ p r : ℝ, lengthScale p N ^ r = lengthScale (p * r) N :=
    fun p r => lengthScale_rpow' p r
  have hnatpow : ∀ p : ℝ, ∀ n : ℕ, lengthScale p N ^ n = lengthScale (p * (n:ℝ)) N :=
    fun p n => lengthScale_natPow' p n
  have hsqrt : ∀ p : ℝ, Real.sqrt (lengthScale p N) = lengthScale (p/2) N :=
    fun p => lengthScale_sqrt' p
  have hsqrtN : Real.sqrt (N : ℝ) = lengthScale (-(1 : ℝ)/2) N := lengthScale_sqrtN'
  have hinv : ∀ p : ℝ, (lengthScale p N)⁻¹ = lengthScale (-p) N :=
    fun p => lengthScale_inv' p
  have hNscale : (N : ℝ) = lengthScale (-1) N := by unfold lengthScale; simp
  simp only [add_div, add_mul, mul_add, mul_assoc, add_assoc, mul_eq_sum1, mul_eq_sum2,
    mul_eq_sum3, mul_eq_sum4, mul_eq_sum7, hdiv, hmul, hrpow, hnatpow, hsqrt, hsqrtN,
    hNscale, hinv, mul_one, one_mul]
  repeat' apply add_le_add
  all_goals
    apply lengthScale_le_lengthScale_of_le (N := N) (hN := hN)
    ring_nf
    linarith [hz.1, hz.2]



lemma sub_mid2First_bound_uniform :
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000 : ℝ), mid2First (expScalesSubcritical z) N ≤ 7 * (N : ℝ) ^ (-midDelta) * (expScalesSubcritical z).H N := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro z hz
  simp only [mid2First, mid0First, mid0Second, mid1First, mid1Second, mid2First, mid2Second,
      mid3, midU, midG, midD, midM1, midM2, midC1, midC2, midX, midKappa,
    expScalesSubcritical, expScales, midSubXi, midSubC, midSubB, midSubL, midSubE, midSubNu, midDelta]
  have hmul : ∀ p q : ℝ, lengthScale p N * lengthScale q N = lengthScale (p + q) N :=
    fun p q => lengthScale_mul p q hN
  have hdiv : ∀ p q : ℝ, lengthScale p N / lengthScale q N = lengthScale (p - q) N :=
    fun p q => lengthScale_div p q hN
  have hrpow : ∀ p r : ℝ, lengthScale p N ^ r = lengthScale (p * r) N :=
    fun p r => lengthScale_rpow' p r
  have hnatpow : ∀ p : ℝ, ∀ n : ℕ, lengthScale p N ^ n = lengthScale (p * (n:ℝ)) N :=
    fun p n => lengthScale_natPow' p n
  have hsqrt : ∀ p : ℝ, Real.sqrt (lengthScale p N) = lengthScale (p/2) N :=
    fun p => lengthScale_sqrt' p
  have hsqrtN : Real.sqrt (N : ℝ) = lengthScale (-(1 : ℝ)/2) N := lengthScale_sqrtN'
  have hinv : ∀ p : ℝ, (lengthScale p N)⁻¹ = lengthScale (-p) N :=
    fun p => lengthScale_inv' p
  have hNscale : (N : ℝ) = lengthScale (-1) N := by unfold lengthScale; simp
  simp only [add_div, add_mul, mul_add, mul_assoc, add_assoc, mul_eq_sum1, mul_eq_sum2,
    mul_eq_sum3, mul_eq_sum4, mul_eq_sum7, hdiv, hmul, hrpow, hnatpow, hsqrt, hsqrtN,
    hNscale, hinv, mul_one, one_mul]
  repeat' apply add_le_add
  all_goals
    apply lengthScale_le_lengthScale_of_le (N := N) (hN := hN)
    ring_nf
    linarith [hz.1, hz.2]



lemma sub_mid2Second_bound_uniform :
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000 : ℝ), mid2Second (expScalesSubcritical z) N ≤ 7 * (N : ℝ) ^ (-midDelta) * (expScalesSubcritical z).H N := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro z hz
  simp only [mid2Second, mid0First, mid0Second, mid1First, mid1Second, mid2First, mid2Second,
      mid3, midU, midG, midD, midM1, midM2, midC1, midC2, midX, midKappa,
    expScalesSubcritical, expScales, midSubXi, midSubC, midSubB, midSubL, midSubE, midSubNu, midDelta]
  have hmul : ∀ p q : ℝ, lengthScale p N * lengthScale q N = lengthScale (p + q) N :=
    fun p q => lengthScale_mul p q hN
  have hdiv : ∀ p q : ℝ, lengthScale p N / lengthScale q N = lengthScale (p - q) N :=
    fun p q => lengthScale_div p q hN
  have hrpow : ∀ p r : ℝ, lengthScale p N ^ r = lengthScale (p * r) N :=
    fun p r => lengthScale_rpow' p r
  have hnatpow : ∀ p : ℝ, ∀ n : ℕ, lengthScale p N ^ n = lengthScale (p * (n:ℝ)) N :=
    fun p n => lengthScale_natPow' p n
  have hsqrt : ∀ p : ℝ, Real.sqrt (lengthScale p N) = lengthScale (p/2) N :=
    fun p => lengthScale_sqrt' p
  have hsqrtN : Real.sqrt (N : ℝ) = lengthScale (-(1 : ℝ)/2) N := lengthScale_sqrtN'
  have hinv : ∀ p : ℝ, (lengthScale p N)⁻¹ = lengthScale (-p) N :=
    fun p => lengthScale_inv' p
  have hNscale : (N : ℝ) = lengthScale (-1) N := by unfold lengthScale; simp
  simp only [add_div, add_mul, mul_add, mul_assoc, add_assoc, mul_eq_sum1, mul_eq_sum2,
    mul_eq_sum3, mul_eq_sum4, mul_eq_sum7, hdiv, hmul, hrpow, hnatpow, hsqrt, hsqrtN,
    hNscale, hinv, mul_one, one_mul]
  repeat' apply add_le_add
  all_goals
    apply lengthScale_le_lengthScale_of_le (N := N) (hN := hN)
    ring_nf
    linarith [hz.1, hz.2]



lemma sub_mid3_bound_uniform :
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000 : ℝ), mid3 (expScalesSubcritical z) N ≤ 4 * (N : ℝ) ^ (-midDelta) * (expScalesSubcritical z).H N := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro z hz
  simp only [mid3, mid0First, mid0Second, mid1First, mid1Second, mid2First, mid2Second,
      mid3, midU, midG, midD, midM1, midM2, midC1, midC2, midX, midKappa,
    expScalesSubcritical, expScales, midSubXi, midSubC, midSubB, midSubL, midSubE, midSubNu, midDelta]
  have hmul : ∀ p q : ℝ, lengthScale p N * lengthScale q N = lengthScale (p + q) N :=
    fun p q => lengthScale_mul p q hN
  have hdiv : ∀ p q : ℝ, lengthScale p N / lengthScale q N = lengthScale (p - q) N :=
    fun p q => lengthScale_div p q hN
  have hrpow : ∀ p r : ℝ, lengthScale p N ^ r = lengthScale (p * r) N :=
    fun p r => lengthScale_rpow' p r
  have hnatpow : ∀ p : ℝ, ∀ n : ℕ, lengthScale p N ^ n = lengthScale (p * (n:ℝ)) N :=
    fun p n => lengthScale_natPow' p n
  have hsqrt : ∀ p : ℝ, Real.sqrt (lengthScale p N) = lengthScale (p/2) N :=
    fun p => lengthScale_sqrt' p
  have hsqrtN : Real.sqrt (N : ℝ) = lengthScale (-(1 : ℝ)/2) N := lengthScale_sqrtN'
  have hinv : ∀ p : ℝ, (lengthScale p N)⁻¹ = lengthScale (-p) N :=
    fun p => lengthScale_inv' p
  have hNscale : (N : ℝ) = lengthScale (-1) N := by unfold lengthScale; simp
  simp only [add_div, add_mul, mul_add, mul_assoc, add_assoc, mul_eq_sum1, mul_eq_sum2,
    mul_eq_sum3, mul_eq_sum4, mul_eq_sum7, hdiv, hmul, hrpow, hnatpow, hsqrt, hsqrtN,
    hNscale, hinv, mul_one, one_mul]
  repeat' apply add_le_add
  all_goals
    apply lengthScale_le_lengthScale_of_le (N := N) (hN := hN)
    ring_nf
    linarith [hz.1, hz.2]



lemma sub_inverse_moment_bound_uniform :
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000 : ℝ),
      (N : ℝ)⁻¹ * (expScalesSubcritical z).r N ^ (-1 + (expScalesSubcritical z).d) ≤ 1 * (N : ℝ) ^ (-midDelta) := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro z hz
  simp only [expScalesSubcritical, expScales, midDelta]
  have hmul : ∀ p q : ℝ, lengthScale p N * lengthScale q N = lengthScale (p + q) N :=
    fun p q => lengthScale_mul p q hN
  have hdiv : ∀ p q : ℝ, lengthScale p N / lengthScale q N = lengthScale (p - q) N :=
    fun p q => lengthScale_div p q hN
  have hrpow : ∀ p r : ℝ, lengthScale p N ^ r = lengthScale (p * r) N :=
    fun p r => lengthScale_rpow' p r
  have hnatpow : ∀ p : ℝ, ∀ n : ℕ, lengthScale p N ^ n = lengthScale (p * (n:ℝ)) N :=
    fun p n => lengthScale_natPow' p n
  have hsqrt : ∀ p : ℝ, Real.sqrt (lengthScale p N) = lengthScale (p/2) N :=
    fun p => lengthScale_sqrt' p
  have hsqrtN : Real.sqrt (N : ℝ) = lengthScale (-(1 : ℝ)/2) N := lengthScale_sqrtN'
  have hinv : ∀ p : ℝ, (lengthScale p N)⁻¹ = lengthScale (-p) N :=
    fun p => lengthScale_inv' p
  have hNscale : (N : ℝ) = lengthScale (-1) N := by unfold lengthScale; simp
  simp only [add_div, add_mul, mul_add, mul_assoc, add_assoc, mul_eq_sum1, mul_eq_sum2,
    mul_eq_sum3, mul_eq_sum4, mul_eq_sum7, hdiv, hmul, hrpow, hnatpow, hsqrt, hsqrtN,
    hNscale, hinv, mul_one, one_mul]
  repeat' apply add_le_add
  all_goals
    apply lengthScale_le_lengthScale_of_le (N := N) (hN := hN)
    ring_nf
    linarith [hz.1, hz.2]



lemma sub_mid0Second_bound_uniform :
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000 : ℝ), mid0Second (expScalesSubcritical z) N ≤ 1 * (N : ℝ) ^ (-midDelta) := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro z hz
  simp only [mid0Second, mid0First, mid0Second, mid1First, mid1Second, mid2First, mid2Second,
      mid3, midU, midG, midD, midM1, midM2, midC1, midC2, midX, midKappa,
    expScalesSubcritical, expScales, midSubXi, midSubC, midSubB, midSubL, midSubE, midSubNu, midDelta]
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _)
    (le_of_lt (lengthScale_pos' (midSubL z) hN))).trans ?_
  try simp only [expScalesSubcritical, expScales, midSubXi, midSubC, midSubB, midSubL, midSubE, midSubNu]
  have hmul : ∀ p q : ℝ, lengthScale p N * lengthScale q N = lengthScale (p + q) N :=
    fun p q => lengthScale_mul p q hN
  have hdiv : ∀ p q : ℝ, lengthScale p N / lengthScale q N = lengthScale (p - q) N :=
    fun p q => lengthScale_div p q hN
  have hrpow : ∀ p r : ℝ, lengthScale p N ^ r = lengthScale (p * r) N :=
    fun p r => lengthScale_rpow' p r
  have hnatpow : ∀ p : ℝ, ∀ n : ℕ, lengthScale p N ^ n = lengthScale (p * (n:ℝ)) N :=
    fun p n => lengthScale_natPow' p n
  have hsqrt : ∀ p : ℝ, Real.sqrt (lengthScale p N) = lengthScale (p/2) N :=
    fun p => lengthScale_sqrt' p
  have hsqrtN : Real.sqrt (N : ℝ) = lengthScale (-(1 : ℝ)/2) N := lengthScale_sqrtN'
  have hinv : ∀ p : ℝ, (lengthScale p N)⁻¹ = lengthScale (-p) N :=
    fun p => lengthScale_inv' p
  have hNscale : (N : ℝ) = lengthScale (-1) N := by unfold lengthScale; simp
  simp only [add_div, add_mul, mul_add, mul_assoc, add_assoc, mul_eq_sum1, mul_eq_sum2,
    mul_eq_sum3, mul_eq_sum4, mul_eq_sum7, hdiv, hmul, hrpow, hnatpow, hsqrt, hsqrtN,
    hNscale, hinv, mul_one, one_mul]
  repeat' apply add_le_add
  all_goals
    apply lengthScale_le_lengthScale_of_le (N := N) (hN := hN)
    ring_nf
    linarith [hz.1, hz.2]




end RieszChaos
