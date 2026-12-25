module

public import RieszChaos.ProofsB.S4.S4Row
public import RieszChaos.ProofsB.S4.S4Aux

/-!
# Scale comparisons and exponent margins for `eq:links`

The arithmetic consequences of `eq:close` (TeX 1364–1370) used when summing
the `eq:links` weights over the row:

* `b' ≤ b ≤ h ≤ 1`;
* the target exponents `a_0, a_1` and the margin `κ = 10^{-5}` satisfy
  `a_1 + 2κ < b' - b` (exponent of `b'/b`) and `a_0 > κ`, so the coarse row
  sum is a negative power of `N`;
* the fine row `(b'/b)^{j-1} D^j ≤ D` with `D = N^{a_1 + 2κ}`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators

namespace RieszChaos

lemma lengthScale_mono_exp {p q : ℝ} (hpq : p ≤ q) {N : ℕ} (hN : 1 ≤ N) :
    lengthScale q N ≤ lengthScale p N := by
  unfold lengthScale
  have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact Real.rpow_le_rpow_of_exponent_le hN' (by linarith)

lemma signH_pos'' (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) : 0 < signH row N :=
  lengthScale_pos row.h hN

lemma signH_le_one'' (row : ScalesRow) (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N) :
    signH row N ≤ 1 := by
  unfold signH
  unfold lengthScale
  have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  refine Real.rpow_le_one_of_one_le_of_nonpos hN' ?_
  rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]

lemma signBPrime_le_signB_le_signH (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) :
    signBPrime row N ≤ signB row N ∧ signB row N ≤ signH row N := by
  constructor
  · unfold signBPrime signB
    refine lengthScale_mono_exp ?_ hN
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  · unfold signB signH
    refine lengthScale_mono_exp ?_ hN
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]

lemma predictionA0_pos (row : ScalesRow) (hrow : IsSignScaleRow row) :
    0 < predictionA0 row := by
  unfold predictionA0
  rcases hrow with rfl | rfl <;>
    norm_num [scalesRowSubcritical, scalesRowCoulomb]

lemma predictionA1_pos (row : ScalesRow) (hrow : IsSignScaleRow row) :
    0 < predictionA1 row := by
  unfold predictionA1
  rcases hrow with rfl | rfl <;>
    norm_num [scalesRowSubcritical, scalesRowCoulomb]

lemma predictionKappa_lt_A0 (row : ScalesRow) (hrow : IsSignScaleRow row) :
    predictionKappa < predictionA0 row := by
  unfold predictionKappa predictionA0
  rcases hrow with rfl | rfl <;>
    norm_num [scalesRowSubcritical, scalesRowCoulomb]

/-- The margin of the fine row: `a_1 + 2κ < b' - b` in both rows. -/
lemma predictionA1_add_two_kappa_lt_bPrime_sub_b (row : ScalesRow)
    (hrow : IsSignScaleRow row) :
    predictionA1 row + 2 * predictionKappa < (row.bPrime : ℝ) - (row.b : ℝ) := by
  unfold predictionA1 predictionKappa
  rcases hrow with rfl | rfl <;>
    norm_num [scalesRowSubcritical, scalesRowCoulomb]

lemma predictionTarget_pos (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) (j : Fin 2) :
    0 < predictionTarget row N j := by
  unfold predictionTarget
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  split_ifs
  · refine Real.rpow_pos_of_pos hNpos _
  · refine Real.rpow_pos_of_pos hNpos _

lemma predictionTarget_zero_le_one (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) :
    predictionTarget row N 0 ≤ 1 := by
  unfold predictionTarget
  simp only [↓reduceIte]
  have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hexp : -predictionA0 row + predictionKappa ≤ 0 := by
    have := predictionKappa_lt_A0 row hrow
    linarith
  exact Real.rpow_le_one_of_one_le_of_nonpos hN' hexp

/-- The ratio exponent inequality: `(b'/b)^{j-1} D^j ≤ D` for
`D = N^{a_1 + 2κ}`. -/
lemma deriv_weight_absorption_fine (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {j : ℕ} (hj : 1 ≤ j) :
    (signBPrime row N / signB row N) ^ (j - 1) *
        ((N : ℝ) ^ (predictionA1 row + 2 * predictionKappa)) ^ j ≤
      (N : ℝ) ^ (predictionA1 row + 2 * predictionKappa) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hbpos : 0 < signB row N := signB_pos' row hN
  have hbp_pos : 0 < signBPrime row N := signBPrime_pos' row hN
  have hratio_eq : signBPrime row N / signB row N =
      (N : ℝ) ^ (-((row.bPrime : ℝ) - (row.b : ℝ))) := by
    unfold signBPrime signB lengthScale
    rw [← Real.rpow_sub hNpos, show -((row.bPrime : ℝ) - (row.b : ℝ)) =
      -((row.bPrime : ℝ)) - -((row.b : ℝ)) by ring]
  rw [hratio_eq]
  have h1 : ((N : ℝ) ^ (-((row.bPrime : ℝ) - (row.b : ℝ)))) ^ (j - 1) =
      (N : ℝ) ^ ((-((row.bPrime : ℝ) - (row.b : ℝ))) * ((j : ℝ) - 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    congr 1
    rw [Nat.cast_sub hj, Nat.cast_one]
  have h2 : ((N : ℝ) ^ (predictionA1 row + 2 * predictionKappa)) ^ j =
      (N : ℝ) ^ ((predictionA1 row + 2 * predictionKappa) * j) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
  rw [h1, h2]
  rw [← Real.rpow_add hNpos]
  have hmargin := predictionA1_add_two_kappa_lt_bPrime_sub_b row hrow
  have hexp_le : (-((row.bPrime : ℝ) - (row.b : ℝ))) * (j - 1) +
      (predictionA1 row + 2 * predictionKappa) * j ≤
      predictionA1 row + 2 * predictionKappa := by
    have hj' : (0 : ℝ) ≤ (j : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      linarith
    have h1' : (-((row.bPrime : ℝ) - (row.b : ℝ))) * (j - 1) +
        (predictionA1 row + 2 * predictionKappa) * j -
        (predictionA1 row + 2 * predictionKappa) =
        ((predictionA1 row + 2 * predictionKappa) -
          ((row.bPrime : ℝ) - (row.b : ℝ))) * ((j : ℝ) - 1) := by
      push_cast
      ring
    have hneg : (predictionA1 row + 2 * predictionKappa) -
        ((row.bPrime : ℝ) - (row.b : ℝ)) ≤ 0 := by linarith
    have hprod : ((predictionA1 row + 2 * predictionKappa) -
        ((row.bPrime : ℝ) - (row.b : ℝ))) * ((j : ℝ) - 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg hj'
    linarith
  exact Real.rpow_le_rpow_of_exponent_le hN' hexp_le

/-- Coarse row smallness: the coarse target is at most `1`, and multiplying
by `(b'/b)^{j-1}` keeps it at most `1`. -/
lemma deriv_weight_coarse_le_one (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {j : ℕ} (hj : 1 ≤ j) :
    (signBPrime row N / signB row N) ^ (j - 1) * predictionTarget row N 0 ≤ 1 := by
  have hratio : signBPrime row N / signB row N ≤ 1 := by
    have hb := (signBPrime_le_signB_le_signH row hrow hN).1
    have hbpos : 0 < signB row N := signB_pos' row hN
    exact div_le_one hbpos |>.mpr hb
  have hratio_nn : 0 ≤ signBPrime row N / signB row N :=
    div_nonneg (signBPrime_pos' row hN).le (signB_pos' row hN).le
  have hpow : (signBPrime row N / signB row N) ^ (j - 1) ≤ 1 := by
    exact pow_le_one₀ hratio_nn hratio
  have htarget := predictionTarget_zero_le_one row hrow hN
  have htarget_nn : 0 ≤ predictionTarget row N 0 := by
    unfold predictionTarget; split_ifs <;> positivity
  calc (signBPrime row N / signB row N) ^ (j - 1) * predictionTarget row N 0
      ≤ 1 * 1 := mul_le_mul hpow htarget htarget_nn zero_le_one
    _ = 1 := one_mul 1

end RieszChaos
