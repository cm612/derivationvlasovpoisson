module

public import RieszChaos.ProofsB.E4Inc.E4IncConditionedPair

/-! # Pair kernel statistics (prefix `sde6_`): E1 and E2

For a probability measure `ν` and a bounded measurable kernel `h`, with `m = ∫∫ h dν dν`,
the ordered pair statistic `(N⁻¹)² ∑_i ∑_{j ≠ i} (h(z i, z j) - m)` has second moment at most
`160 (N⁻¹ α² + N⁻² β²)` under `Measure.pi (fun _ => ν)`, where `α²` bounds the two one-variable
projections `∫ h(x,·)dν` and `∫ h(·,y)dν` in `L²(ν)` and `β²` bounds `∫∫ h² dν dν`.
The kernel bound used in the proof never enters the final constant. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos.ProofsB.E4Inc

variable {X : Type*} [MeasurableSpace X]

/-- Absolute bound of a probability integral. -/
lemma sde6_abs_integral_le {ν : Measure X} [IsProbabilityMeasure ν] (f : X → ℝ) {C : ℝ}
    (hf : ∀ x, |f x| ≤ C) : |∫ x, f x ∂ν| ≤ |C| := by
  have hf' : ∀ x, ‖f x‖ ≤ |C| := fun x => by
    rw [Real.norm_eq_abs]; exact (hf x).trans (le_abs_self C)
  have h := norm_integral_le_of_norm_le_const (μ := ν) (ae_of_all _ hf')
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
  exact h

/-- Square of a function bounded by `K` is integrable. -/
lemma sde6_sq_int {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g : Ω → ℝ} (hg : Measurable g) {K : ℝ} (hK : ∀ w, |g w| ≤ K) :
    Integrable (fun w => (g w) ^ 2) μ :=
  inde_int_bdd μ _ (hg.pow_const 2) (K ^ 2) (fun w => by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hK w) 2)

/-- Measurability of the row integral of a jointly measurable kernel. -/
lemma sde6_rowA_meas {ν : Measure X} [SFinite ν] {h : X → X → ℝ}
    (hhm : Measurable (Function.uncurry h)) : Measurable (fun x => ∫ y, h x y ∂ν) :=
  hhm.stronglyMeasurable.integral_prod_right'.measurable

/-- Measurability of the column integral of a jointly measurable kernel. -/
lemma sde6_colA_meas {ν : Measure X} [SFinite ν] {h : X → X → ℝ}
    (hhm : Measurable (Function.uncurry h)) : Measurable (fun y => ∫ x, h x y ∂ν) :=
  ((hhm.comp measurable_swap).stronglyMeasurable.integral_prod_right').measurable

lemma sde6_rowR_meas {ν : Measure X} [SFinite ν] {h : X → X → ℝ}
    (hhm : Measurable (Function.uncurry h)) : Measurable (pairRowMean ν h) :=
  (sde6_rowA_meas (ν := ν) hhm).sub measurable_const

lemma sde6_colR_meas {ν : Measure X} [SFinite ν] {h : X → X → ℝ}
    (hhm : Measurable (Function.uncurry h)) : Measurable (pairColMean ν h) :=
  (sde6_colA_meas (ν := ν) hhm).sub measurable_const

lemma sde6_rowR_bdd {ν : Measure X} [IsProbabilityMeasure ν] {h : X → X → ℝ} {C : ℝ}
    (hhb : ∀ x y, |h x y| ≤ C) (x : X) : |pairRowMean ν h x| ≤ 2 * |C| := by
  have h1 : |∫ y, h x y ∂ν| ≤ |C| := sde6_abs_integral_le (fun y => h x y) (hhb x)
  have h2 : |pairOverallMean ν h| ≤ |C| :=
    sde6_abs_integral_le (fun p : X × X => h p.1 p.2) (fun p => hhb p.1 p.2)
  unfold pairRowMean
  calc |(∫ y, h x y ∂ν) - pairOverallMean ν h|
      ≤ |∫ y, h x y ∂ν| + |pairOverallMean ν h| := abs_sub _ _
    _ ≤ 2 * |C| := by linarith

lemma sde6_colR_bdd {ν : Measure X} [IsProbabilityMeasure ν] {h : X → X → ℝ} {C : ℝ}
    (hhb : ∀ x y, |h x y| ≤ C) (y : X) : |pairColMean ν h y| ≤ 2 * |C| := by
  have h1 : |∫ x, h x y ∂ν| ≤ |C| := sde6_abs_integral_le (fun x => h x y) (fun x => hhb x y)
  have h2 : |pairOverallMean ν h| ≤ |C| :=
    sde6_abs_integral_le (fun p : X × X => h p.1 p.2) (fun p => hhb p.1 p.2)
  unfold pairColMean
  calc |(∫ x, h x y ∂ν) - pairOverallMean ν h|
      ≤ |∫ x, h x y ∂ν| + |pairOverallMean ν h| := abs_sub _ _
    _ ≤ 2 * |C| := by linarith

/-- The row projection has second moment at most the second moment of the row integrals. -/
lemma sde6_rowR_sq_le {ν : Measure X} [IsProbabilityMeasure ν] {h : X → X → ℝ}
    (hhm : Measurable (Function.uncurry h)) {C : ℝ} (hhb : ∀ x y, |h x y| ≤ C) {α : ℝ}
    (hA : ∫ x, (∫ y, h x y ∂ν) ^ 2 ∂ν ≤ α ^ 2) :
    ∫ x, (pairRowMean ν h x) ^ 2 ∂ν ≤ α ^ 2 := by
  have hI : Integrable (Function.uncurry h) (ν.prod ν) :=
    integrable_bdd_prob hhm (fun p => hhb p.1 p.2)
  have hAint : Integrable (fun x => ∫ y, h x y ∂ν) ν := hI.integral_prod_left
  have hA2 : Integrable (fun x => (∫ y, h x y ∂ν) ^ 2) ν :=
    sde6_sq_int (sde6_rowA_meas (ν := ν) hhm) (fun x => sde6_abs_integral_le (fun y => h x y) (hhb x))
  have hRint : Integrable (pairRowMean ν h) ν := by
    unfold pairRowMean
    exact hAint.sub (integrable_const _)
  have hR_mean : ∫ x, pairRowMean ν h x ∂ν = 0 := pairRowMean_mean_zero h hhm hhb
  have hpt : ∀ x, (pairRowMean ν h x) ^ 2 =
      (∫ y, h x y ∂ν) ^ 2 - 2 * pairOverallMean ν h * pairRowMean ν h x - (pairOverallMean ν h) ^ 2 := by
    intro x
    unfold pairRowMean
    ring
  have e1 : ∫ x, ((∫ y, h x y ∂ν) ^ 2 - 2 * pairOverallMean ν h * pairRowMean ν h x
      - (pairOverallMean ν h) ^ 2) ∂ν =
      ∫ x, (∫ y, h x y ∂ν) ^ 2 ∂ν - 2 * pairOverallMean ν h * ∫ x, pairRowMean ν h x ∂ν
        - (pairOverallMean ν h) ^ 2 := by
    have hI1 : Integrable (fun x => (∫ y, h x y ∂ν) ^ 2 - 2 * pairOverallMean ν h * pairRowMean ν h x) ν :=
      hA2.sub (hRint.const_mul _)
    have hI2 : Integrable (fun x => 2 * pairOverallMean ν h * pairRowMean ν h x) ν :=
      hRint.const_mul _
    rw [integral_sub hI1 (integrable_const _), integral_sub hA2 hI2, integral_const_mul]
    simp [probReal_univ]
  calc ∫ x, (pairRowMean ν h x) ^ 2 ∂ν
      = ∫ x, ((∫ y, h x y ∂ν) ^ 2 - 2 * pairOverallMean ν h * pairRowMean ν h x
          - (pairOverallMean ν h) ^ 2) ∂ν := by
        congr 1
        funext x
        exact hpt x
    _ = ∫ x, (∫ y, h x y ∂ν) ^ 2 ∂ν - 2 * pairOverallMean ν h * ∫ x, pairRowMean ν h x ∂ν
          - (pairOverallMean ν h) ^ 2 := e1
    _ ≤ α ^ 2 := by
        rw [hR_mean]
        nlinarith [sq_nonneg (pairOverallMean ν h)]

/-- Column version, obtained from the row version by exchanging the two variables. -/
lemma sde6_colR_sq_le {ν : Measure X} [IsProbabilityMeasure ν] {h : X → X → ℝ}
    (hhm : Measurable (Function.uncurry h)) {C : ℝ} (hhb : ∀ x y, |h x y| ≤ C) {α : ℝ}
    (hB : ∫ y, (∫ x, h x y ∂ν) ^ 2 ∂ν ≤ α ^ 2) :
    ∫ y, (pairColMean ν h y) ^ 2 ∂ν ≤ α ^ 2 := by
  have hrow := sde6_rowR_sq_le (ν := ν) (h := fun x y => h y x) (hhm.comp measurable_swap)
    (fun x y => hhb y x) (α := α) hB
  have hM : pairOverallMean ν (fun x y => h y x) = pairOverallMean ν h := by
    unfold pairOverallMean
    exact integral_prod_swap (fun p : X × X => h p.1 p.2) (μ := ν) (ν := ν)
  have hcol : ∀ y, pairColMean ν h y = pairRowMean ν (fun x y => h y x) y := by
    intro y
    unfold pairColMean pairRowMean
    rw [hM]
  calc ∫ y, (pairColMean ν h y) ^ 2 ∂ν
      = ∫ y, (pairRowMean ν (fun x y => h y x) y) ^ 2 ∂ν := by
        congr 1
        funext y
        rw [hcol y]
    _ ≤ α ^ 2 := hrow

/-- Second moment of the centred empirical row mean. -/
lemma sde6_P_sq_le {N : ℕ} (hN : 1 ≤ N) {ν : Measure X} [IsProbabilityMeasure ν] {h : X → X → ℝ}
    (hhm : Measurable (Function.uncurry h)) {C : ℝ} (hhb : ∀ x y, |h x y| ≤ C) {α : ℝ}
    (hA : ∫ x, (∫ y, h x y ∂ν) ^ 2 ∂ν ≤ α ^ 2) :
    ∫ W : Fin N → X, ((N : ℝ)⁻¹ * ∑ i : Fin N, pairRowMean ν h (W i)) ^ 2
        ∂(Measure.pi fun _ : Fin N => ν) ≤ (N : ℝ)⁻¹ * α ^ 2 :=
  (empiricalMean_sq_le hN ν (pairRowMean ν h) (sde6_rowR_meas hhm) (sde6_rowR_bdd hhb)
      (pairRowMean_mean_zero h hhm hhb)).trans
    (mul_le_mul_of_nonneg_left (sde6_rowR_sq_le hhm hhb hA) (by positivity))

/-- Second moment of the centred empirical column mean. -/
lemma sde6_Q_sq_le {N : ℕ} (hN : 1 ≤ N) {ν : Measure X} [IsProbabilityMeasure ν] {h : X → X → ℝ}
    (hhm : Measurable (Function.uncurry h)) {C : ℝ} (hhb : ∀ x y, |h x y| ≤ C) {α : ℝ}
    (hB : ∫ y, (∫ x, h x y ∂ν) ^ 2 ∂ν ≤ α ^ 2) :
    ∫ W : Fin N → X, ((N : ℝ)⁻¹ * ∑ i : Fin N, pairColMean ν h (W i)) ^ 2
        ∂(Measure.pi fun _ : Fin N => ν) ≤ (N : ℝ)⁻¹ * α ^ 2 :=
  (empiricalMean_sq_le hN ν (pairColMean ν h) (sde6_colR_meas hhm) (sde6_colR_bdd hhb)
      (pairColMean_mean_zero h hhm hhb)).trans
    (mul_le_mul_of_nonneg_left (sde6_colR_sq_le hhm hhb hB) (by positivity))

/-- Bound of an averaged sum of a bounded function. -/
lemma sde6_avg_bdd {N : ℕ} (hN : 1 ≤ N) {f : X → ℝ} {K : ℝ} (hf : ∀ x, |f x| ≤ K)
    (W : Fin N → X) : |(N : ℝ)⁻¹ * ∑ i : Fin N, f (W i)| ≤ K := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hs : |∑ i : Fin N, f (W i)| ≤ N * K := by
    calc |∑ i : Fin N, f (W i)| ≤ ∑ i : Fin N, |f (W i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin N, K := Finset.sum_le_sum fun i _ => hf _
      _ = N * K := by simp
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hNpos.le)]
  calc (N : ℝ)⁻¹ * |∑ i : Fin N, f (W i)| ≤ (N : ℝ)⁻¹ * (N * K) :=
        mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hNpos.le)
    _ = K := by field_simp

/-- Bound of the normalised off-diagonal double sum. -/
lemma sde6_double_bdd {N : ℕ} (hN : 1 ≤ N) (k : Fin N → Fin N → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hk : ∀ i j, |k i j| ≤ K) :
    |((N : ℝ)⁻¹) ^ 2 * ∑ i : Fin N, ∑ j ∈ univ.erase i, k i j| ≤ K := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hinner : ∀ i : Fin N, |∑ j ∈ univ.erase i, k i j| ≤ N * K := by
    intro i
    calc |∑ j ∈ univ.erase i, k i j| ≤ ∑ j ∈ univ.erase i, |k i j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ univ.erase i, K := Finset.sum_le_sum fun j _ => hk i j
      _ = ((univ.erase i).card : ℝ) * K := by simp
      _ ≤ (N : ℝ) * K := by
          apply mul_le_mul_of_nonneg_right _ hK
          have h1 : (univ.erase i).card ≤ (univ : Finset (Fin N)).card :=
            Finset.card_le_card (Finset.erase_subset _ _)
          rw [Finset.card_univ, Fintype.card_fin] at h1
          exact_mod_cast h1
  have hs : |∑ i : Fin N, ∑ j ∈ univ.erase i, k i j| ≤ N * (N * K) := by
    calc |∑ i : Fin N, ∑ j ∈ univ.erase i, k i j|
        ≤ ∑ i : Fin N, |∑ j ∈ univ.erase i, k i j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin N, (N : ℝ) * K := Finset.sum_le_sum fun i _ => hinner i
      _ = N * (N * K) := by simp
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((N : ℝ)⁻¹) ^ 2)]
  calc ((N : ℝ)⁻¹) ^ 2 * |∑ i : Fin N, ∑ j ∈ univ.erase i, k i j|
      ≤ ((N : ℝ)⁻¹) ^ 2 * (N * (N * K)) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = K := by field_simp

/-- Off-diagonal sum over `univ.erase i` as a sum with an indicator. -/
lemma sde6_erase_eq {N : ℕ} (k : Fin N → Fin N → ℝ) (i : Fin N) :
    ∑ j ∈ univ.erase i, k i j = ∑ j : Fin N, (if i ≠ j then k i j else 0) := by
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp [Finset.mem_erase, eq_comm]

/-- Pure algebra: the centred off-diagonal sum equals the indicator form minus the overall mean
contribution, and the row and column projections cancel exactly. -/
lemma sde6_alg {N : ℕ} (hN : 1 ≤ N) (k : Fin N → Fin N → ℝ) (M P Q : ℝ) :
    ((N : ℝ)⁻¹) ^ 2 * ∑ i : Fin N, ∑ j ∈ univ.erase i, (k i j - M) =
      (((N : ℝ)⁻¹) ^ 2 * ∑ i : Fin N, ∑ j : Fin N, (if i ≠ j then k i j else 0)
          - ((N : ℝ) - 1) / N * (P + Q + M)) + ((N : ℝ) - 1) / N * (P + Q) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrow : ∀ i : Fin N, ∑ j ∈ univ.erase i, (k i j - M) =
      ∑ j : Fin N, (if i ≠ j then k i j else 0) - ((N : ℝ) - 1) * M := by
    intro i
    rw [Finset.sum_sub_distrib, sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one,
      sde6_erase_eq]
  rw [Finset.sum_congr rfl (fun i _ => hrow i), Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- The centred ordered pair statistic `N⁻² ∑_i ∑_{j ≠ i} (h(W i, W j) - m)`, `m = ∫∫h`. -/
noncomputable def sde6G (N : ℕ) (ν : Measure X) (h : X → X → ℝ) (W : Fin N → X) : ℝ :=
  ((N : ℝ)⁻¹) ^ 2 * ∑ i : Fin N, ∑ j ∈ univ.erase i,
    (h (W i) (W j) - ∫ p : X × X, h p.1 p.2 ∂(ν.prod ν))

/-- The indicator form of the statistic, minus the row and column projections. -/
noncomputable def sde6F (N : ℕ) (ν : Measure X) (h : X → X → ℝ) (W : Fin N → X) : ℝ :=
  ((N : ℝ)⁻¹) ^ 2 * ∑ i : Fin N, ∑ j : Fin N, (if i ≠ j then h (W i) (W j) else 0)
    - ((N : ℝ) - 1) / N * ((N : ℝ)⁻¹ * ∑ i : Fin N, pairRowMean ν h (W i)
      + (N : ℝ)⁻¹ * ∑ i : Fin N, pairColMean ν h (W i) + pairOverallMean ν h)

/-- Empirical row projection `N⁻¹ ∑_i R(W i)`. -/
noncomputable def sde6P (N : ℕ) (ν : Measure X) (h : X → X → ℝ) (W : Fin N → X) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, pairRowMean ν h (W i)

/-- Empirical column projection `N⁻¹ ∑_i S(W i)`. -/
noncomputable def sde6Q (N : ℕ) (ν : Measure X) (h : X → X → ℝ) (W : Fin N → X) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, pairColMean ν h (W i)

/-- Pure quadratic inequality used pointwise. -/
lemma sde6_quad (F P Q c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (F + c * (P + Q)) ^ 2 ≤ 2 * F ^ 2 + 4 * P ^ 2 + 4 * Q ^ 2 := by
  have hc2 : c ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg (F - c * (P + Q)), mul_nonneg (sq_nonneg (P + Q)) (by linarith : (0:ℝ) ≤ 1 - c ^ 2),
    sq_nonneg (P - Q)]

/-- **E1.** Second moment of the centred ordered pair statistic. -/
theorem sde6_pair {N : ℕ} (hN : 2 ≤ N) (ν : Measure X) [IsProbabilityMeasure ν]
    (h : X → X → ℝ) (hhm : Measurable (Function.uncurry h)) {C : ℝ} (hhb : ∀ x y, |h x y| ≤ C)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hrow : ∫ x, (∫ y, h x y ∂ν) ^ 2 ∂ν ≤ α ^ 2)
    (hcol : ∫ y, (∫ x, h x y ∂ν) ^ 2 ∂ν ≤ α ^ 2)
    (hsq : ∫ p : X × X, (h p.1 p.2) ^ 2 ∂(ν.prod ν) ≤ β ^ 2) :
    ∫ W : Fin N → X, (sde6G N ν h W) ^ 2 ∂(Measure.pi fun _ : Fin N => ν) ≤
      160 * (((N : ℝ)⁻¹) * α ^ 2 + ((N : ℝ)⁻¹) ^ 2 * β ^ 2) := by
  have hN1 : 1 ≤ N := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < N := by linarith
  have hM_bd : |∫ p : X × X, h p.1 p.2 ∂(ν.prod ν)| ≤ |C| :=
    sde6_abs_integral_le (fun p : X × X => h p.1 p.2) (fun p => hhb p.1 p.2)
  have hGeq : ∀ W, sde6G N ν h W =
      sde6F N ν h W + ((N : ℝ) - 1) / N * (sde6P N ν h W + sde6Q N ν h W) := by
    intro W
    unfold sde6G sde6F sde6P sde6Q
    exact sde6_alg hN1 (fun i j => h (W i) (W j)) _ _ _
  have hPm : Measurable (sde6P N ν h) := by
    unfold sde6P
    exact measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      (sde6_rowR_meas hhm).comp (measurable_pi_apply i))
  have hQm : Measurable (sde6Q N ν h) := by
    unfold sde6Q
    exact measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      (sde6_colR_meas hhm).comp (measurable_pi_apply i))
  have hGm : Measurable (sde6G N ν h) := by
    unfold sde6G
    exact measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      Finset.measurable_sum _ fun j _ => by
        have hpair : Measurable (fun W : Fin N → X => (W i, W j)) :=
          (measurable_pi_apply i).prodMk (measurable_pi_apply j)
        have hij : Measurable (fun W : Fin N → X => h (W i) (W j)) := hhm.comp hpair
        exact hij.sub measurable_const)
  have hFm : Measurable (sde6F N ν h) := by
    have e : sde6F N ν h = fun W => sde6G N ν h W
        - ((N : ℝ) - 1) / N * (sde6P N ν h W + sde6Q N ν h W) := by
      funext W
      rw [hGeq W]
      ring
    rw [e]
    exact hGm.sub (measurable_const.mul (hPm.add hQm))
  have hkb : ∀ W : Fin N → X, ∀ i j : Fin N,
      |h (W i) (W j) - ∫ p : X × X, h p.1 p.2 ∂(ν.prod ν)| ≤ 2 * |C| := by
    intro W i j
    have h1 := hhb (W i) (W j)
    have h2 := hM_bd
    have h3 := abs_sub (h (W i) (W j)) (∫ p : X × X, h p.1 p.2 ∂(ν.prod ν))
    linarith [le_abs_self C, abs_nonneg C]
  have hGb : ∀ W, |sde6G N ν h W| ≤ 2 * |C| := by
    intro W
    unfold sde6G
    exact sde6_double_bdd hN1 (fun i j => h (W i) (W j) - ∫ p : X × X, h p.1 p.2 ∂(ν.prod ν))
      (by positivity) (fun i j => hkb W i j)
  have hPb : ∀ W, |sde6P N ν h W| ≤ 2 * |C| := fun W => by
    unfold sde6P
    exact sde6_avg_bdd hN1 (sde6_rowR_bdd hhb) W
  have hQb : ∀ W, |sde6Q N ν h W| ≤ 2 * |C| := fun W => by
    unfold sde6Q
    exact sde6_avg_bdd hN1 (sde6_colR_bdd hhb) W
  have hc0 : 0 ≤ ((N : ℝ) - 1) / N := div_nonneg (by linarith) hNpos.le
  have hc1 : ((N : ℝ) - 1) / N ≤ 1 := (div_le_one hNpos).mpr (by linarith)
  have hFb : ∀ W, |sde6F N ν h W| ≤ 6 * |C| := by
    intro W
    have e : sde6F N ν h W = sde6G N ν h W
        - ((N : ℝ) - 1) / N * (sde6P N ν h W + sde6Q N ν h W) := by
      rw [hGeq W]
      ring
    have hs : |((N : ℝ) - 1) / N * (sde6P N ν h W + sde6Q N ν h W)| ≤ 4 * |C| := by
      rw [abs_mul, abs_of_nonneg hc0]
      calc ((N : ℝ) - 1) / N * |sde6P N ν h W + sde6Q N ν h W|
          ≤ 1 * |sde6P N ν h W + sde6Q N ν h W| :=
            mul_le_mul_of_nonneg_right hc1 (abs_nonneg _)
        _ ≤ 4 * |C| := by
            have := abs_add_le (sde6P N ν h W) (sde6Q N ν h W)
            linarith [hPb W, hQb W]
    rw [e]
    have := abs_sub (sde6G N ν h W) (((N : ℝ) - 1) / N * (sde6P N ν h W + sde6Q N ν h W))
    linarith [hGb W]
  have hF2 : ∫ W : Fin N → X, (sde6F N ν h W) ^ 2 ∂(Measure.pi fun _ : Fin N => ν) ≤
      ((N : ℝ)⁻¹) ^ 2 * (80 * β ^ 2) :=
    (orderedPair_residual_sq_le hN ν h hhm hhb).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by norm_num)) (by positivity))
  have hP2 : ∫ W : Fin N → X, (sde6P N ν h W) ^ 2 ∂(Measure.pi fun _ : Fin N => ν) ≤
      (N : ℝ)⁻¹ * α ^ 2 := sde6_P_sq_le hN1 hhm hhb hrow
  have hQ2 : ∫ W : Fin N → X, (sde6Q N ν h W) ^ 2 ∂(Measure.pi fun _ : Fin N => ν) ≤
      (N : ℝ)⁻¹ * α ^ 2 := sde6_Q_sq_le hN1 hhm hhb hcol
  have hIG : Integrable (fun W => (sde6G N ν h W) ^ 2) (Measure.pi fun _ : Fin N => ν) :=
    sde6_sq_int hGm hGb
  have hIF : Integrable (fun W => (sde6F N ν h W) ^ 2) (Measure.pi fun _ : Fin N => ν) :=
    sde6_sq_int hFm hFb
  have hIP : Integrable (fun W => (sde6P N ν h W) ^ 2) (Measure.pi fun _ : Fin N => ν) :=
    sde6_sq_int hPm hPb
  have hIQ : Integrable (fun W => (sde6Q N ν h W) ^ 2) (Measure.pi fun _ : Fin N => ν) :=
    sde6_sq_int hQm hQb
  have h1 : Integrable (fun W => 2 * (sde6F N ν h W) ^ 2) (Measure.pi fun _ : Fin N => ν) :=
    hIF.const_mul 2
  have h2 : Integrable (fun W => 4 * (sde6P N ν h W) ^ 2) (Measure.pi fun _ : Fin N => ν) :=
    hIP.const_mul 4
  have h3 : Integrable (fun W => 4 * (sde6Q N ν h W) ^ 2) (Measure.pi fun _ : Fin N => ν) :=
    hIQ.const_mul 4
  have h12 : Integrable (fun W => 2 * (sde6F N ν h W) ^ 2 + 4 * (sde6P N ν h W) ^ 2)
      (Measure.pi fun _ : Fin N => ν) := h1.add h2
  have hRI : Integrable (fun W => 2 * (sde6F N ν h W) ^ 2 + 4 * (sde6P N ν h W) ^ 2
      + 4 * (sde6Q N ν h W) ^ 2) (Measure.pi fun _ : Fin N => ν) := h12.add h3
  have hmono : ∫ W, (sde6G N ν h W) ^ 2 ∂(Measure.pi fun _ : Fin N => ν) ≤
      ∫ W, (2 * (sde6F N ν h W) ^ 2 + 4 * (sde6P N ν h W) ^ 2 + 4 * (sde6Q N ν h W) ^ 2)
        ∂(Measure.pi fun _ : Fin N => ν) :=
    integral_mono hIG hRI (fun W => by
      rw [hGeq W]
      exact sde6_quad _ _ _ _ hc0 hc1)
  have hsplit : ∫ W, (2 * (sde6F N ν h W) ^ 2 + 4 * (sde6P N ν h W) ^ 2 + 4 * (sde6Q N ν h W) ^ 2)
      ∂(Measure.pi fun _ : Fin N => ν) =
      2 * ∫ W, (sde6F N ν h W) ^ 2 ∂(Measure.pi fun _ : Fin N => ν)
        + 4 * ∫ W, (sde6P N ν h W) ^ 2 ∂(Measure.pi fun _ : Fin N => ν)
        + 4 * ∫ W, (sde6Q N ν h W) ^ 2 ∂(Measure.pi fun _ : Fin N => ν) := by
    rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul, integral_const_mul,
      integral_const_mul]
  have hpos : 0 ≤ (N : ℝ)⁻¹ * α ^ 2 := by positivity
  have hpos2 : 0 ≤ ((N : ℝ)⁻¹) ^ 2 * β ^ 2 := by positivity
  nlinarith [hmono, hsplit, hF2, hP2, hQ2, hpos, hpos2]

end RieszChaos.ProofsB
