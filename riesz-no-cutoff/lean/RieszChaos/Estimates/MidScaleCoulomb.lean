module

public import RieszChaos.Estimates.MidScaleSubcritical

@[expose] public section

open Filter MeasureTheory
open scoped Topology InnerProduct InnerProductSpace

namespace RieszChaos
/-! ## Explicit bounds for the Coulomb row -/

lemma coul_mid0First_bound (z : ℝ) (hz : z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000 : ℝ)) :
    ∀ᶠ N : ℕ in atTop, mid0First (expScalesCoulomb z) N ≤ 2 * (N : ℝ) ^ (-midDelta) := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  simp only [mid0First, mid0First, mid0Second, mid1First, mid1Second, mid2First, mid2Second,
      mid3, midU, midG, midD, midM1, midM2, midC1, midC2, midX, midKappa,
    expScalesCoulomb, expScales, midDelta]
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


lemma coul_mid0First (z : ℝ) (hz : z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000 : ℝ)) :
    IsLittlePower (mid0First (expScalesCoulomb z)) (fun _ => 1) := by
  apply isLittlePower_one_of_eventually_bound (δ := midDelta) (C := 2)
  · norm_num [midDelta]
  · norm_num
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact (expScales_mid_nonneg 0 z (95 / 1000) (7635 / 10000) (2868 / 10000) (2858 / 10000) (5712 / 10000) (159 / 1000) (19 / 400) N hN).1
  · exact coul_mid0First_bound z hz
lemma coul_mid1First_bound (z : ℝ) (hz : z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000 : ℝ)) :
    ∀ᶠ N : ℕ in atTop, mid1First (expScalesCoulomb z) N ≤ 2 * (N : ℝ) ^ (-midDelta) * (expScalesCoulomb z).H N := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  simp only [mid1First, mid0First, mid0Second, mid1First, mid1Second, mid2First, mid2Second,
      mid3, midU, midG, midD, midM1, midM2, midC1, midC2, midX, midKappa,
    expScalesCoulomb, expScales, midDelta]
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


lemma coul_mid1First (z : ℝ) (hz : z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000 : ℝ)) :
    IsLittlePower (mid1First (expScalesCoulomb z)) ((expScalesCoulomb z).H) := by
  apply isLittlePower_of_eventually_bound (B := (expScalesCoulomb z).H) (δ := midDelta) (C := 2)
  · norm_num [midDelta]
  · norm_num
  · filter_upwards [eventually_ge_atTop 1] with N hN
    change 0 < lengthScale (-(19 / 400 : ℝ)) N
    exact lengthScale_pos' _ hN
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact (expScales_mid_nonneg 0 z (95 / 1000) (7635 / 10000) (2868 / 10000) (2858 / 10000) (5712 / 10000) (159 / 1000) (19 / 400) N hN).2.2.1
  · exact coul_mid1First_bound z hz
lemma coul_mid1Second_bound (z : ℝ) (hz : z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000 : ℝ)) :
    ∀ᶠ N : ℕ in atTop, mid1Second (expScalesCoulomb z) N ≤ 1 * (N : ℝ) ^ (-midDelta) * (expScalesCoulomb z).H N := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  simp only [mid1Second, mid0First, mid0Second, mid1First, mid1Second, mid2First, mid2Second,
      mid3, midU, midG, midD, midM1, midM2, midC1, midC2, midX, midKappa,
    expScalesCoulomb, expScales, midDelta]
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


lemma coul_mid1Second (z : ℝ) (hz : z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000 : ℝ)) :
    IsLittlePower (mid1Second (expScalesCoulomb z)) ((expScalesCoulomb z).H) := by
  apply isLittlePower_of_eventually_bound (B := (expScalesCoulomb z).H) (δ := midDelta) (C := 1)
  · norm_num [midDelta]
  · norm_num
  · filter_upwards [eventually_ge_atTop 1] with N hN
    change 0 < lengthScale (-(19 / 400 : ℝ)) N
    exact lengthScale_pos' _ hN
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact (expScales_mid_nonneg 0 z (95 / 1000) (7635 / 10000) (2868 / 10000) (2858 / 10000) (5712 / 10000) (159 / 1000) (19 / 400) N hN).2.2.2.1
  · exact coul_mid1Second_bound z hz
lemma coul_mid2First_bound (z : ℝ) (hz : z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000 : ℝ)) :
    ∀ᶠ N : ℕ in atTop, mid2First (expScalesCoulomb z) N ≤ 7 * (N : ℝ) ^ (-midDelta) * (expScalesCoulomb z).H N := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  simp only [mid2First, mid0First, mid0Second, mid1First, mid1Second, mid2First, mid2Second,
      mid3, midU, midG, midD, midM1, midM2, midC1, midC2, midX, midKappa,
    expScalesCoulomb, expScales, midDelta]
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


lemma coul_mid2First (z : ℝ) (hz : z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000 : ℝ)) :
    IsLittlePower (mid2First (expScalesCoulomb z)) ((expScalesCoulomb z).H) := by
  apply isLittlePower_of_eventually_bound (B := (expScalesCoulomb z).H) (δ := midDelta) (C := 7)
  · norm_num [midDelta]
  · norm_num
  · filter_upwards [eventually_ge_atTop 1] with N hN
    change 0 < lengthScale (-(19 / 400 : ℝ)) N
    exact lengthScale_pos' _ hN
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact (expScales_mid_nonneg 0 z (95 / 1000) (7635 / 10000) (2868 / 10000) (2858 / 10000) (5712 / 10000) (159 / 1000) (19 / 400) N hN).2.2.2.2.1
  · exact coul_mid2First_bound z hz
lemma coul_mid2Second_bound (z : ℝ) (hz : z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000 : ℝ)) :
    ∀ᶠ N : ℕ in atTop, mid2Second (expScalesCoulomb z) N ≤ 7 * (N : ℝ) ^ (-midDelta) * (expScalesCoulomb z).H N := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  simp only [mid2Second, mid0First, mid0Second, mid1First, mid1Second, mid2First, mid2Second,
      mid3, midU, midG, midD, midM1, midM2, midC1, midC2, midX, midKappa,
    expScalesCoulomb, expScales, midDelta]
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


lemma coul_mid2Second (z : ℝ) (hz : z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000 : ℝ)) :
    IsLittlePower (mid2Second (expScalesCoulomb z)) ((expScalesCoulomb z).H) := by
  apply isLittlePower_of_eventually_bound (B := (expScalesCoulomb z).H) (δ := midDelta) (C := 7)
  · norm_num [midDelta]
  · norm_num
  · filter_upwards [eventually_ge_atTop 1] with N hN
    change 0 < lengthScale (-(19 / 400 : ℝ)) N
    exact lengthScale_pos' _ hN
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact (expScales_mid_nonneg 0 z (95 / 1000) (7635 / 10000) (2868 / 10000) (2858 / 10000) (5712 / 10000) (159 / 1000) (19 / 400) N hN).2.2.2.2.2.1
  · exact coul_mid2Second_bound z hz
lemma coul_mid3_bound (z : ℝ) (hz : z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000 : ℝ)) :
    ∀ᶠ N : ℕ in atTop, mid3 (expScalesCoulomb z) N ≤ 4 * (N : ℝ) ^ (-midDelta) * (expScalesCoulomb z).H N := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  simp only [mid3, mid0First, mid0Second, mid1First, mid1Second, mid2First, mid2Second,
      mid3, midU, midG, midD, midM1, midM2, midC1, midC2, midX, midKappa,
    expScalesCoulomb, expScales, midDelta]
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


lemma coul_mid3 (z : ℝ) (hz : z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000 : ℝ)) :
    IsLittlePower (mid3 (expScalesCoulomb z)) ((expScalesCoulomb z).H) := by
  apply isLittlePower_of_eventually_bound (B := (expScalesCoulomb z).H) (δ := midDelta) (C := 4)
  · norm_num [midDelta]
  · norm_num
  · filter_upwards [eventually_ge_atTop 1] with N hN
    change 0 < lengthScale (-(19 / 400 : ℝ)) N
    exact lengthScale_pos' _ hN
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact (expScales_mid_nonneg 0 z (95 / 1000) (7635 / 10000) (2868 / 10000) (2858 / 10000) (5712 / 10000) (159 / 1000) (19 / 400) N hN).2.2.2.2.2.2.1
  · exact coul_mid3_bound z hz
lemma coul_inverse_moment_bound (z : ℝ) (hz : z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000 : ℝ)) :
    ∀ᶠ N : ℕ in atTop,
      (N : ℝ)⁻¹ * (expScalesCoulomb z).r N ^ (-1 + (expScalesCoulomb z).d) ≤ 1 * (N : ℝ) ^ (-midDelta) := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  simp only [expScalesCoulomb, expScales, midDelta]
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


lemma coul_inverse_moment (z : ℝ) (hz : z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000 : ℝ)) :
    IsLittlePower (fun N => (N : ℝ)⁻¹ * (expScalesCoulomb z).r N ^ (-1 + (expScalesCoulomb z).d))
      (fun _ => 1) := by
  apply isLittlePower_one_of_eventually_bound (δ := midDelta) (C := 1)
  · norm_num [midDelta]
  · norm_num
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact (expScales_mid_nonneg 0 z (95 / 1000) (7635 / 10000) (2868 / 10000) (2858 / 10000) (5712 / 10000) (159 / 1000) (19 / 400) N hN).2.2.2.2.2.2.2
  · exact coul_inverse_moment_bound z hz
lemma coul_mid0Second_bound (z : ℝ) (hz : z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000 : ℝ)) :
    ∀ᶠ N : ℕ in atTop, mid0Second (expScalesCoulomb z) N ≤ 1 * (N : ℝ) ^ (-midDelta) := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  simp only [mid0Second, mid0First, mid0Second, mid1First, mid1Second, mid2First, mid2Second,
      mid3, midU, midG, midD, midM1, midM2, midC1, midC2, midX, midKappa,
    expScalesCoulomb, expScales, midDelta]
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _)
    (le_of_lt (lengthScale_pos' ((2858 / 10000 : ℝ)) hN))).trans ?_
  try simp only [expScalesCoulomb, expScales]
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


lemma coul_mid0Second (z : ℝ) (hz : z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000 : ℝ)) :
    IsLittlePower (mid0Second (expScalesCoulomb z)) (fun _ => 1) := by
  apply isLittlePower_one_of_eventually_bound (δ := midDelta) (C := 1)
  · norm_num [midDelta]
  · norm_num
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact (expScales_mid_nonneg 0 z (95 / 1000) (7635 / 10000) (2868 / 10000) (2858 / 10000) (5712 / 10000) (159 / 1000) (19 / 400) N hN).2.1
  · exact coul_mid0Second_bound z hz

noncomputable def midScaleDataSubcritical (z : ℝ) (hz : z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000 : ℝ)) :
    MidScaleData where
  toMidScales := expScalesSubcritical z
  d_nonneg := by norm_num [expScalesSubcritical, expScales]
  d_lt_half := by norm_num [expScalesSubcritical, expScales]
  r_power := isPowerScale_lengthScale (z)
  h_power := isPowerScale_lengthScale (midSubXi * z)
  c_power := isPowerScale_lengthScale (midSubC z)
  B_power := isPowerScale_lengthScale (midSubB z)
  L_power := isPowerScale_lengthScale (midSubL z)
  e_power := isPowerScale_lengthScale (midSubE z)
  nu_power := isPowerScale_lengthScale (midSubNu z)
  positive_lengths := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact expScales_positive_lengths (73 / 1000) z (midSubXi * z) (midSubC z) (midSubB z) (midSubL z) (midSubE z) (midSubNu z) 0 N hN
  r_le_h := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    apply lengthScale_le_lengthScale_of_le (N := N) (hN := hN)
    try simp only [expScalesSubcritical, expScales, midSubXi]
    linarith [hz.1]
  h_little := by
    show IsLittlePower (lengthScale (midSubXi * z)) (fun _ => 1)
    apply isLittlePower_lengthScale_one
    simp only [midSubXi]
    linarith [hz.1]
  c_little_B := by
    show IsLittlePower (lengthScale (midSubC z)) (lengthScale (midSubB z))
    apply isLittlePower_lengthScale
    simp only [midSubC, midSubB]
    linarith [hz.1, hz.2]
  B_little_L := by
    show IsLittlePower (lengthScale (midSubB z)) (lengthScale (midSubL z))
    apply isLittlePower_lengthScale
    simp only [midSubB, midSubL]
    linarith [hz.1, hz.2]
  L_little_h := by
    show IsLittlePower (lengthScale (midSubL z)) (lengthScale (midSubXi * z))
    apply isLittlePower_lengthScale
    simp only [midSubL, midSubXi]
    linarith [hz.1, hz.2]
  B_little_nu := by
    show IsLittlePower (lengthScale (midSubB z)) (lengthScale (midSubNu z))
    apply isLittlePower_lengthScale
    simp only [midSubB, midSubNu]
    linarith [hz.1, hz.2]
  nu_little_one := by
    show IsLittlePower (lengthScale (midSubNu z)) (fun _ => 1)
    apply isLittlePower_lengthScale_one
    simp only [midSubNu]
    linarith [hz.1, hz.2]
  e_little_one := by
    show IsLittlePower (lengthScale (midSubE z)) (fun _ => 1)
    apply isLittlePower_lengthScale_one
    simp only [midSubE]
    linarith [hz.1, hz.2]
  H_ge_one := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    change 1 ≤ lengthScale (-(0 : ℝ)) N
    exact lengthScale_neg_ge_one (by norm_num) hN
  inverse_moment_little := sub_inverse_moment z hz
  mid0_first := sub_mid0First z hz
  mid0_second := sub_mid0Second z hz
  mid1_first := sub_mid1First z hz
  mid1_second := sub_mid1Second z hz
  mid2_first := sub_mid2First z hz
  mid2_second := sub_mid2Second z hz
  mid3_little := sub_mid3 z hz

noncomputable def midScaleDataCoulomb (z : ℝ) (hz : z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000 : ℝ)) :
    MidScaleData where
  toMidScales := expScalesCoulomb z
  d_nonneg := by norm_num [expScalesCoulomb, expScales]
  d_lt_half := by norm_num [expScalesCoulomb, expScales]
  r_power := isPowerScale_lengthScale (z)
  h_power := isPowerScale_lengthScale (95 / 1000)
  c_power := isPowerScale_lengthScale (7635 / 10000)
  B_power := isPowerScale_lengthScale (2868 / 10000)
  L_power := isPowerScale_lengthScale (2858 / 10000)
  e_power := isPowerScale_lengthScale (5712 / 10000)
  nu_power := isPowerScale_lengthScale (159 / 1000)
  positive_lengths := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact expScales_positive_lengths 0 z (95 / 1000) (7635 / 10000) (2868 / 10000) (2858 / 10000) (5712 / 10000) (159 / 1000) (19 / 400) N hN
  r_le_h := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    apply lengthScale_le_lengthScale_of_le (N := N) (hN := hN)
    try simp only [expScalesCoulomb, expScales]
    linarith [hz.1]
  h_little := by
    show IsLittlePower (lengthScale (95 / 1000)) (fun _ => 1)
    apply isLittlePower_lengthScale_one
    norm_num
  c_little_B := by
    show IsLittlePower (lengthScale (7635 / 10000)) (lengthScale (2868 / 10000))
    apply isLittlePower_lengthScale
    norm_num
  B_little_L := by
    show IsLittlePower (lengthScale (2868 / 10000)) (lengthScale (2858 / 10000))
    apply isLittlePower_lengthScale
    norm_num
  L_little_h := by
    show IsLittlePower (lengthScale (2858 / 10000)) (lengthScale (95 / 1000))
    apply isLittlePower_lengthScale
    norm_num
  B_little_nu := by
    show IsLittlePower (lengthScale (2868 / 10000)) (lengthScale (159 / 1000))
    apply isLittlePower_lengthScale
    norm_num
  nu_little_one := by
    show IsLittlePower (lengthScale (159 / 1000)) (fun _ => 1)
    apply isLittlePower_lengthScale_one
    norm_num
  e_little_one := by
    show IsLittlePower (lengthScale (5712 / 10000)) (fun _ => 1)
    apply isLittlePower_lengthScale_one
    norm_num
  H_ge_one := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    change 1 ≤ lengthScale (-(19 / 400 : ℝ)) N
    exact lengthScale_neg_ge_one (by norm_num) hN
  inverse_moment_little := coul_inverse_moment z hz
  mid0_first := coul_mid0First z hz
  mid0_second := coul_mid0Second z hz
  mid1_first := coul_mid1First z hz
  mid1_second := coul_mid1Second z hz
  mid2_first := coul_mid2First z hz
  mid2_second := coul_mid2Second z hz
  mid3_little := coul_mid3 z hz

theorem exists_midScaleData_explicit_subcritical : Nonempty MidScaleData :=
  ⟨midScaleDataSubcritical (17 / 100) (by constructor <;> norm_num)⟩

theorem exists_midScaleData_explicit_coulomb : Nonempty MidScaleData :=
  ⟨midScaleDataCoulomb (95 / 1000) (by constructor <;> norm_num)⟩

theorem exists_midScaleData_explicit : Nonempty MidScaleData :=
  exists_midScaleData_explicit_subcritical


end RieszChaos
