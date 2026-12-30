module

public import RieszChaos.Estimates.MidScaleRelationsA

@[expose] public section

open Filter MeasureTheory
open scoped Topology InnerProduct InnerProductSpace

namespace RieszChaos
lemma coul_mid0First_bound_uniform :
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000 : ℝ), mid0First (expScalesCoulomb z) N ≤ 2 * (N : ℝ) ^ (-midDelta) := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro z hz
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



lemma coul_mid1First_bound_uniform :
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000 : ℝ), mid1First (expScalesCoulomb z) N ≤ 2 * (N : ℝ) ^ (-midDelta) * (expScalesCoulomb z).H N := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro z hz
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



lemma coul_mid1Second_bound_uniform :
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000 : ℝ), mid1Second (expScalesCoulomb z) N ≤ 1 * (N : ℝ) ^ (-midDelta) * (expScalesCoulomb z).H N := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro z hz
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



lemma coul_mid2First_bound_uniform :
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000 : ℝ), mid2First (expScalesCoulomb z) N ≤ 7 * (N : ℝ) ^ (-midDelta) * (expScalesCoulomb z).H N := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro z hz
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



lemma coul_mid2Second_bound_uniform :
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000 : ℝ), mid2Second (expScalesCoulomb z) N ≤ 7 * (N : ℝ) ^ (-midDelta) * (expScalesCoulomb z).H N := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro z hz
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



lemma coul_mid3_bound_uniform :
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000 : ℝ), mid3 (expScalesCoulomb z) N ≤ 4 * (N : ℝ) ^ (-midDelta) * (expScalesCoulomb z).H N := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro z hz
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



lemma coul_inverse_moment_bound_uniform :
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000 : ℝ),
      (N : ℝ)⁻¹ * (expScalesCoulomb z).r N ^ (-1 + (expScalesCoulomb z).d) ≤ 1 * (N : ℝ) ^ (-midDelta) := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro z hz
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



lemma coul_mid0Second_bound_uniform :
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000 : ℝ), mid0Second (expScalesCoulomb z) N ≤ 1 * (N : ℝ) ^ (-midDelta) := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro z hz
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



def UniformLittlePowerWith (K : Set ℝ) (c : ℝ) (A B : ℝ → ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ z ∈ K,
    A z N ≤ C * (N : ℝ) ^ (-c) * B z N

lemma lengthScale_uniform_bound {K : Set ℝ} {p q : ℝ → ℝ} {c : ℝ}
    (h : ∀ z ∈ K, q z + c ≤ p z) :
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ K,
      lengthScale (p z) N ≤ 1 * (N : ℝ) ^ (-c) * lengthScale (q z) N := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro z hz
  have hmul : lengthScale c N * lengthScale (q z) N = lengthScale (c + q z) N :=
    lengthScale_mul c (q z) hN
  have h1 : (1 : ℝ) * (N : ℝ) ^ (-c) * lengthScale (q z) N =
      lengthScale c N * lengthScale (q z) N := by simp [lengthScale]
  rw [h1, hmul]
  apply lengthScale_le_lengthScale_of_le (N := N) (hN := hN)
  linarith [h z hz]

lemma lengthScale_uniform_bound_one {K : Set ℝ} {p : ℝ → ℝ} {c : ℝ}
    (h : ∀ z ∈ K, c ≤ p z) :
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ K,
      lengthScale (p z) N ≤ 1 * (N : ℝ) ^ (-c) * 1 := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro z hz
  have h1 : (1 : ℝ) * (N : ℝ) ^ (-c) * 1 = lengthScale c N := by simp [lengthScale]
  rw [h1]
  apply lengthScale_le_lengthScale_of_le (N := N) (hN := hN)
  linarith [h z hz]

structure UniformMidScaleRelations (K : Set ℝ) (sc : ℝ → MidScales) where
  delta : ℝ
  delta_pos : 0 < delta
  h_little : UniformLittlePowerWith K delta
    (fun z N => (sc z).h N) (fun _ _ => 1)
  c_little_B : UniformLittlePowerWith K delta
    (fun z N => (sc z).c N) (fun z N => (sc z).B N)
  B_little_L : UniformLittlePowerWith K delta
    (fun z N => (sc z).B N) (fun z N => (sc z).L N)
  L_little_h : UniformLittlePowerWith K delta
    (fun z N => (sc z).L N) (fun z N => (sc z).h N)
  B_little_nu : UniformLittlePowerWith K delta
    (fun z N => (sc z).B N) (fun z N => (sc z).nu N)
  nu_little_one : UniformLittlePowerWith K delta
    (fun z N => (sc z).nu N) (fun _ _ => 1)
  e_little_one : UniformLittlePowerWith K delta
    (fun z N => (sc z).e N) (fun _ _ => 1)
  inverse_moment_little : UniformLittlePowerWith K delta
    (fun z N => (N : ℝ)⁻¹ * (sc z).r N ^ (-1 + (sc z).d)) (fun _ _ => 1)
  mid0_first : UniformLittlePowerWith K delta
    (fun z N => mid0First (sc z) N) (fun _ _ => 1)
  mid0_second : UniformLittlePowerWith K delta
    (fun z N => mid0Second (sc z) N) (fun _ _ => 1)
  mid1_first : UniformLittlePowerWith K delta
    (fun z N => mid1First (sc z) N) (fun z N => (sc z).H N)
  mid1_second : UniformLittlePowerWith K delta
    (fun z N => mid1Second (sc z) N) (fun z N => (sc z).H N)
  mid2_first : UniformLittlePowerWith K delta
    (fun z N => mid2First (sc z) N) (fun z N => (sc z).H N)
  mid2_second : UniformLittlePowerWith K delta
    (fun z N => mid2Second (sc z) N) (fun z N => (sc z).H N)
  mid3_little : UniformLittlePowerWith K delta
    (fun z N => mid3 (sc z) N) (fun z N => (sc z).H N)


end RieszChaos
