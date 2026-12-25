module

public import RieszChaos.Estimates.MidScaleBasic

@[expose] public section

open Filter MeasureTheory
open scoped Topology InnerProduct InnerProductSpace

namespace RieszChaos
/-! ## Explicit bounds for the Subcritical row -/

lemma sub_mid0First_bound (z : ℝ) (hz : z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000 : ℝ)) :
    ∀ᶠ N : ℕ in atTop, mid0First (expScalesSubcritical z) N ≤ 2 * (N : ℝ) ^ (-midDelta) := by
  filter_upwards [eventually_ge_atTop 1] with N hN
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


lemma sub_mid0First (z : ℝ) (hz : z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000 : ℝ)) :
    IsLittlePower (mid0First (expScalesSubcritical z)) (fun _ => 1) := by
  apply isLittlePower_one_of_eventually_bound (δ := midDelta) (C := 2)
  · norm_num [midDelta]
  · norm_num
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact (expScales_mid_nonneg (73 / 1000) z (midSubXi * z) (midSubC z) (midSubB z) (midSubL z) (midSubE z) (midSubNu z) 0 N hN).1
  · exact sub_mid0First_bound z hz
lemma sub_mid1First_bound (z : ℝ) (hz : z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000 : ℝ)) :
    ∀ᶠ N : ℕ in atTop, mid1First (expScalesSubcritical z) N ≤ 2 * (N : ℝ) ^ (-midDelta) * (expScalesSubcritical z).H N := by
  filter_upwards [eventually_ge_atTop 1] with N hN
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


lemma sub_mid1First (z : ℝ) (hz : z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000 : ℝ)) :
    IsLittlePower (mid1First (expScalesSubcritical z)) ((expScalesSubcritical z).H) := by
  apply isLittlePower_of_eventually_bound (B := (expScalesSubcritical z).H) (δ := midDelta) (C := 2)
  · norm_num [midDelta]
  · norm_num
  · filter_upwards [eventually_ge_atTop 1] with N hN
    change 0 < lengthScale (-(0 : ℝ)) N
    exact lengthScale_pos' _ hN
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact (expScales_mid_nonneg (73 / 1000) z (midSubXi * z) (midSubC z) (midSubB z) (midSubL z) (midSubE z) (midSubNu z) 0 N hN).2.2.1
  · exact sub_mid1First_bound z hz
lemma sub_mid1Second_bound (z : ℝ) (hz : z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000 : ℝ)) :
    ∀ᶠ N : ℕ in atTop, mid1Second (expScalesSubcritical z) N ≤ 1 * (N : ℝ) ^ (-midDelta) * (expScalesSubcritical z).H N := by
  filter_upwards [eventually_ge_atTop 1] with N hN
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


lemma sub_mid1Second (z : ℝ) (hz : z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000 : ℝ)) :
    IsLittlePower (mid1Second (expScalesSubcritical z)) ((expScalesSubcritical z).H) := by
  apply isLittlePower_of_eventually_bound (B := (expScalesSubcritical z).H) (δ := midDelta) (C := 1)
  · norm_num [midDelta]
  · norm_num
  · filter_upwards [eventually_ge_atTop 1] with N hN
    change 0 < lengthScale (-(0 : ℝ)) N
    exact lengthScale_pos' _ hN
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact (expScales_mid_nonneg (73 / 1000) z (midSubXi * z) (midSubC z) (midSubB z) (midSubL z) (midSubE z) (midSubNu z) 0 N hN).2.2.2.1
  · exact sub_mid1Second_bound z hz
lemma sub_mid2First_bound (z : ℝ) (hz : z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000 : ℝ)) :
    ∀ᶠ N : ℕ in atTop, mid2First (expScalesSubcritical z) N ≤ 7 * (N : ℝ) ^ (-midDelta) * (expScalesSubcritical z).H N := by
  filter_upwards [eventually_ge_atTop 1] with N hN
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


lemma sub_mid2First (z : ℝ) (hz : z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000 : ℝ)) :
    IsLittlePower (mid2First (expScalesSubcritical z)) ((expScalesSubcritical z).H) := by
  apply isLittlePower_of_eventually_bound (B := (expScalesSubcritical z).H) (δ := midDelta) (C := 7)
  · norm_num [midDelta]
  · norm_num
  · filter_upwards [eventually_ge_atTop 1] with N hN
    change 0 < lengthScale (-(0 : ℝ)) N
    exact lengthScale_pos' _ hN
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact (expScales_mid_nonneg (73 / 1000) z (midSubXi * z) (midSubC z) (midSubB z) (midSubL z) (midSubE z) (midSubNu z) 0 N hN).2.2.2.2.1
  · exact sub_mid2First_bound z hz
lemma sub_mid2Second_bound (z : ℝ) (hz : z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000 : ℝ)) :
    ∀ᶠ N : ℕ in atTop, mid2Second (expScalesSubcritical z) N ≤ 7 * (N : ℝ) ^ (-midDelta) * (expScalesSubcritical z).H N := by
  filter_upwards [eventually_ge_atTop 1] with N hN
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


lemma sub_mid2Second (z : ℝ) (hz : z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000 : ℝ)) :
    IsLittlePower (mid2Second (expScalesSubcritical z)) ((expScalesSubcritical z).H) := by
  apply isLittlePower_of_eventually_bound (B := (expScalesSubcritical z).H) (δ := midDelta) (C := 7)
  · norm_num [midDelta]
  · norm_num
  · filter_upwards [eventually_ge_atTop 1] with N hN
    change 0 < lengthScale (-(0 : ℝ)) N
    exact lengthScale_pos' _ hN
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact (expScales_mid_nonneg (73 / 1000) z (midSubXi * z) (midSubC z) (midSubB z) (midSubL z) (midSubE z) (midSubNu z) 0 N hN).2.2.2.2.2.1
  · exact sub_mid2Second_bound z hz
lemma sub_mid3_bound (z : ℝ) (hz : z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000 : ℝ)) :
    ∀ᶠ N : ℕ in atTop, mid3 (expScalesSubcritical z) N ≤ 4 * (N : ℝ) ^ (-midDelta) * (expScalesSubcritical z).H N := by
  filter_upwards [eventually_ge_atTop 1] with N hN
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


lemma sub_mid3 (z : ℝ) (hz : z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000 : ℝ)) :
    IsLittlePower (mid3 (expScalesSubcritical z)) ((expScalesSubcritical z).H) := by
  apply isLittlePower_of_eventually_bound (B := (expScalesSubcritical z).H) (δ := midDelta) (C := 4)
  · norm_num [midDelta]
  · norm_num
  · filter_upwards [eventually_ge_atTop 1] with N hN
    change 0 < lengthScale (-(0 : ℝ)) N
    exact lengthScale_pos' _ hN
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact (expScales_mid_nonneg (73 / 1000) z (midSubXi * z) (midSubC z) (midSubB z) (midSubL z) (midSubE z) (midSubNu z) 0 N hN).2.2.2.2.2.2.1
  · exact sub_mid3_bound z hz
lemma sub_inverse_moment_bound (z : ℝ) (hz : z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000 : ℝ)) :
    ∀ᶠ N : ℕ in atTop,
      (N : ℝ)⁻¹ * (expScalesSubcritical z).r N ^ (-1 + (expScalesSubcritical z).d) ≤ 1 * (N : ℝ) ^ (-midDelta) := by
  filter_upwards [eventually_ge_atTop 1] with N hN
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


lemma sub_inverse_moment (z : ℝ) (hz : z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000 : ℝ)) :
    IsLittlePower (fun N => (N : ℝ)⁻¹ * (expScalesSubcritical z).r N ^ (-1 + (expScalesSubcritical z).d))
      (fun _ => 1) := by
  apply isLittlePower_one_of_eventually_bound (δ := midDelta) (C := 1)
  · norm_num [midDelta]
  · norm_num
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact (expScales_mid_nonneg (73 / 1000) z (midSubXi * z) (midSubC z) (midSubB z) (midSubL z) (midSubE z) (midSubNu z) 0 N hN).2.2.2.2.2.2.2
  · exact sub_inverse_moment_bound z hz
lemma sub_mid0Second_bound (z : ℝ) (hz : z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000 : ℝ)) :
    ∀ᶠ N : ℕ in atTop, mid0Second (expScalesSubcritical z) N ≤ 1 * (N : ℝ) ^ (-midDelta) := by
  filter_upwards [eventually_ge_atTop 1] with N hN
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


lemma sub_mid0Second (z : ℝ) (hz : z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000 : ℝ)) :
    IsLittlePower (mid0Second (expScalesSubcritical z)) (fun _ => 1) := by
  apply isLittlePower_one_of_eventually_bound (δ := midDelta) (C := 1)
  · norm_num [midDelta]
  · norm_num
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact (expScales_mid_nonneg (73 / 1000) z (midSubXi * z) (midSubC z) (midSubB z) (midSubL z) (midSubE z) (midSubNu z) 0 N hN).2.1
  · exact sub_mid0Second_bound z hz

end RieszChaos
