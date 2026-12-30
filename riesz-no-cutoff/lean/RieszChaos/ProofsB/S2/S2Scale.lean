module

public import RieszChaos.Estimates.SignDefsPart1
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import RieszChaos.ProofsB.S2.S2Defs

/-!
# Elementary scale and radius facts for S2

Basic consequences of the two rows of `eq:scales` for the prediction
radius `B_l(W)`, the velocity threshold `θ_l`, and the relative
mollifier `ρ_l(W)`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace RieszChaos

/-- The two rows satisfy `0 ≤ d < 1/2`. -/
lemma s2_row_d_nonneg_and_lt_half {row : ScalesRow} (hrow : IsSignScaleRow row) :
    0 ≤ (row.d : ℝ) ∧ (row.d : ℝ) < 1 / 2 := by
  rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]

/-- The two rows have `h`-exponent smaller than both `b` and `b'`. -/
lemma s2_row_h_lt_b {row : ScalesRow} (hrow : IsSignScaleRow row) :
    row.h < row.b ∧ row.h < row.bPrime := by
  rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]

/-- Positivity of the scale `h = N^{-x}` for `N ≥ 1`. -/
lemma s2_signH_pos (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) : 0 < signH row N :=
  lengthScale_pos _ hN

/-- Strict comparison of length scales at `N ≥ 2`. -/
lemma s2_lengthScale_lt_iff {p q : ℝ} {N : ℕ} (hN : 2 ≤ N) :
    lengthScale p N < lengthScale q N ↔ q < p := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  unfold lengthScale
  rw [Real.rpow_lt_rpow_left_iff hN1]
  constructor <;> intro h <;> linarith

/-- For the two rows and `N ≥ 2`, both `b` and `b'` are smaller than `h`. -/
lemma s2_radius_lt_h {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 2 ≤ N) :
    signB row N < signH row N ∧ signBPrime row N < signH row N := by
  have hb := s2_row_h_lt_b hrow
  constructor
  · unfold signB signH
    rw [s2_lengthScale_lt_iff hN]
    exact_mod_cast hb.1
  · unfold signBPrime signH
    rw [s2_lengthScale_lt_iff hN]
    exact_mod_cast hb.2

/-- Positivity of `b` and `b'` scales. -/
lemma s2_signB_pos (row : ScalesRow) {N : ℕ} (hN : 2 ≤ N) : 0 < signB row N := by
  have hN1 : 1 ≤ N := by omega
  exact lengthScale_pos _ hN1

lemma s2_signBPrime_pos (row : ScalesRow) {N : ℕ} (hN : 2 ≤ N) : 0 < signBPrime row N := by
  have hN1 : 1 ≤ N := by omega
  exact lengthScale_pos _ hN1

/-- Identity for the exponent of `θ_l`: `1/(1+p) = (1-d)/(2-d)`. -/
lemma s2_theta_exponent {row : ScalesRow} (hrow : IsSignScaleRow row) :
    1 / (1 + predictionP row) = (1 - (row.d : ℝ)) / (2 - (row.d : ℝ)) := by
  have hd : (row.d : ℝ) < 1 := by
    have h := (s2_row_d_nonneg_and_lt_half hrow).2
    linarith
  unfold predictionP
  have h1 : (1 : ℝ) - (row.d : ℝ) ≠ 0 := by linarith
  have h2 : (2 : ℝ) - (row.d : ℝ) ≠ 0 := by linarith
  rw [show (1 : ℝ) + 1 / (1 - (row.d : ℝ)) = (2 - (row.d : ℝ)) / (1 - (row.d : ℝ)) by
    field_simp [h1]; ring]
  field_simp [h1, h2]

/-- `predictionP` is positive for the rows. -/
lemma s2_predictionP_pos {row : ScalesRow} (hrow : IsSignScaleRow row) :
    0 < predictionP row := by
  have hd := (s2_row_d_nonneg_and_lt_half hrow).2
  unfold predictionP
  exact one_div_pos.mpr (by linarith)

/-- `predictionP ≤ 2` for the rows (since `d < 1/2`). -/
lemma s2_predictionP_le_two {row : ScalesRow} (hrow : IsSignScaleRow row) :
    predictionP row ≤ 2 := by
  have h := (s2_row_d_nonneg_and_lt_half hrow).2
  unfold predictionP
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - (row.d : ℝ))]
  linarith

/-- `θ_l > 0` whenever `lval > 0` and `N ≥ 1`. -/
lemma s2_predictionTheta_pos (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ}
    (hl : 0 < lval) : 0 < predictionTheta row N lval :=
  predictionTheta_pos row hN hl

/-- If `0 < lval < h` and `N ≥ 1`, then `θ_l < 1`. -/
lemma s2_predictionTheta_lt_one {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ}
    (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (hlh : lval < signH row N) :
    predictionTheta row N lval < 1 := by
  unfold predictionTheta
  apply Real.rpow_lt_one (div_nonneg hl.le (s2_signH_pos row hN).le)
  · rw [div_lt_one (s2_signH_pos row hN)]; exact hlh
  · exact one_div_pos.mpr (by linarith [s2_predictionP_pos hrow])

/-- Identity `lval / h = θ_l ^ (1 + p)` (for `lval > 0`). -/
lemma s2_div_h_eq_theta_rpow {row : ScalesRow} (hrow : IsSignScaleRow row) (N : ℕ)
    {lval : ℝ} (hl : 0 < lval) (hh : 0 < signH row N) :
    lval / signH row N = predictionTheta row N lval ^ (1 + predictionP row) := by
  unfold predictionTheta
  have hbase : 0 < lval / signH row N := div_pos hl hh
  have hpos : 0 < 1 + predictionP row := by linarith [s2_predictionP_pos hrow]
  rw [← Real.rpow_mul hbase.le]
  rw [one_div_mul_cancel hpos.ne']
  exact (Real.rpow_one _).symm

/-- Basic `ρ_l` squared identity. -/
lemma s2_predictionRho_sq (row : ScalesRow) (N : ℕ) (lval : ℝ) (W : Pos) :
    predictionRho row N lval W ^ 2 =
      (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) / (1 + ‖W‖ ^ 2) := by
  unfold predictionRho
  rw [Real.sq_sqrt (by positivity)]

/-- For `θ ≤ 1`, `θ ≤ ρ_l(W) ≤ 1`. -/
lemma s2_predictionRho_bounds (row : ScalesRow) (N : ℕ) (lval : ℝ) (W : Pos)
    (hθ0 : 0 < predictionTheta row N lval) (hθ1 : predictionTheta row N lval ≤ 1) :
    predictionTheta row N lval ≤ predictionRho row N lval W ∧
      predictionRho row N lval W ≤ 1 := by
  have hsq := s2_predictionRho_sq row N lval W
  have hW : 0 ≤ ‖W‖ ^ 2 := sq_nonneg _
  have hden : 0 < 1 + ‖W‖ ^ 2 := by positivity
  have hpos : 0 ≤ predictionRho row N lval W := by
    unfold predictionRho; positivity
  have hθsq : predictionTheta row N lval ^ 2 ≤ 1 := by
    nlinarith [hθ0, hθ1, sq_nonneg (predictionTheta row N lval - 1)]
  constructor
  · have h2 : predictionTheta row N lval ^ 2 ≤
        (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) / (1 + ‖W‖ ^ 2) := by
      rw [le_div_iff₀ hden]
      nlinarith [hθsq, hW, mul_le_mul_of_nonneg_right hθsq hW]
    have := (sq_le_sq₀ hθ0.le hpos).mp ?_
    · exact this
    rw [hsq]; exact h2
  · have h2 : (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) / (1 + ‖W‖ ^ 2) ≤ 1 := by
      rw [div_le_one hden]
      linarith [hθsq]
    have hsqle : predictionRho row N lval W ^ 2 ≤ 1 ^ 2 := by
      rw [hsq]; simpa using h2
    exact (sq_le_sq₀ hpos (by norm_num)).mp hsqle

/-- Positivity of `B_l(W)`. -/
lemma s2_predictionRadius_pos (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ}
    (hl : 0 < lval) (W : Pos) : 0 < predictionRadius row N lval W :=
  predictionRadius_pos row hN hl W

/-- Lower bound `l ≤ B_l(W)` when `θ_l ≤ 1`. -/
lemma s2_predictionRadius_ge_lval {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ}
    {lval : ℝ} (hl : 0 < lval) (W : Pos)
    (hθ0 : 0 < predictionTheta row N lval) (hθ1 : predictionTheta row N lval ≤ 1) :
    lval ≤ predictionRadius row N lval W := by
  unfold predictionRadius
  have hb := s2_predictionRho_bounds row N lval W hθ0 hθ1
  have hpos : 0 < predictionRho row N lval W := lt_of_lt_of_le hθ0 hb.1
  have hp : 0 ≤ predictionP row := (s2_predictionP_pos hrow).le
  have hpow : 1 ≤ predictionRho row N lval W ^ (-predictionP row) := by
    have h := Real.rpow_le_rpow_of_nonpos hpos hb.2 (by linarith [s2_predictionP_pos hrow] : -predictionP row ≤ 0)
    simpa [Real.one_rpow] using h
  calc lval = lval * 1 := by ring
    _ ≤ lval * predictionRho row N lval W ^ (-predictionP row) :=
        mul_le_mul_of_nonneg_left hpow hl.le
    _ = lval * predictionRho row N lval W ^ (-predictionP row) := rfl

/-- Upper bound `B_l(W) ≤ h θ_l` on the two rows. -/
lemma s2_predictionRadius_le_h_theta {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ}
    (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (hlh : lval < signH row N) (W : Pos) :
    predictionRadius row N lval W ≤ signH row N * predictionTheta row N lval := by
  have hhpos : 0 < signH row N := s2_signH_pos row hN
  have hθ0 : 0 < predictionTheta row N lval := s2_predictionTheta_pos row hN hl
  have hθ1 : predictionTheta row N lval ≤ 1 :=
    (s2_predictionTheta_lt_one hrow hN hl hlh).le
  have hb := s2_predictionRho_bounds row N lval W hθ0 hθ1
  have hρpos : 0 < predictionRho row N lval W := lt_of_lt_of_le hθ0 hb.1
  have hp : 0 ≤ predictionP row := (s2_predictionP_pos hrow).le
  have hpow : predictionRho row N lval W ^ (-predictionP row) ≤
      predictionTheta row N lval ^ (-predictionP row) :=
    Real.rpow_le_rpow_of_nonpos hθ0 hb.1 (by linarith : -predictionP row ≤ 0)
  have hlval_eq : lval = signH row N * predictionTheta row N lval ^ (1 + predictionP row) := by
    have h := s2_div_h_eq_theta_rpow hrow N hl hhpos
    rw [div_eq_iff hhpos.ne'] at h
    calc lval = predictionTheta row N lval ^ (1 + predictionP row) * signH row N := h
      _ = signH row N * predictionTheta row N lval ^ (1 + predictionP row) := by ring
  have hmul : lval * predictionTheta row N lval ^ (-predictionP row) =
      signH row N * predictionTheta row N lval := by
    nth_rewrite 1 [hlval_eq]
    have hadd : predictionTheta row N lval ^ (1 + predictionP row) *
        predictionTheta row N lval ^ (-predictionP row) = predictionTheta row N lval := by
      rw [← Real.rpow_add hθ0]
      have : (1 + predictionP row) + (-predictionP row) = 1 := by ring
      rw [this, Real.rpow_one]
    calc signH row N * predictionTheta row N lval ^ (1 + predictionP row) *
          predictionTheta row N lval ^ (-predictionP row)
        = signH row N * (predictionTheta row N lval ^ (1 + predictionP row) *
            predictionTheta row N lval ^ (-predictionP row)) := by ring
      _ = signH row N * predictionTheta row N lval := by rw [hadd]
  unfold predictionRadius
  calc lval * predictionRho row N lval W ^ (-predictionP row)
      ≤ lval * predictionTheta row N lval ^ (-predictionP row) :=
        mul_le_mul_of_nonneg_left hpow hl.le
    _ = signH row N * predictionTheta row N lval := hmul

/-- The `h`-exponent of both rows is nonnegative. -/
lemma s2_row_h_nonneg {row : ScalesRow} (hrow : IsSignScaleRow row) : 0 ≤ row.h := by
  rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]

/-- `h = N^{-x} ≤ 1` for `N ≥ 1`. -/
lemma s2_signH_le_one {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N) :
    signH row N ≤ 1 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hh : (0 : ℝ) ≤ (row.h : ℝ) := by exact_mod_cast s2_row_h_nonneg hrow
  have h := Real.rpow_le_one_of_one_le_of_nonpos hN1 (neg_nonpos.mpr hh)
  simpa [signH, lengthScale] using h

/-- Both radius exponents `b, b'` are at most `1` on the rows. -/
lemma s2_row_b_le_one {row : ScalesRow} (hrow : IsSignScaleRow row) :
    row.b ≤ 1 ∧ row.bPrime ≤ 1 := by
  rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]

/-- For a valid radius `l`, `log(1/l) ≤ log N` for `N ≥ 1`. -/
lemma s2_log_inv_radius_le {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ}
    (hN : 1 ≤ N) {lval : ℝ} (hlval : IsS2Radius row N lval) :
    Real.log (1 / lval) ≤ Real.log N := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : 0 < (N : ℝ) := by linarith
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hb := s2_row_b_le_one hrow
  rcases hlval with hl | hl
  · have hb0 : 0 < row.b := by
      have h := (s2_row_h_lt_b hrow).1
      have hh := s2_row_h_nonneg hrow
      exact lt_of_le_of_lt hh h
    have hbpos : 0 < (row.b : ℝ) := by exact_mod_cast hb0
    have hbp1 : (row.b : ℝ) ≤ 1 := by exact_mod_cast hb.1
    have hl' : lval = (N : ℝ) ^ (-(row.b : ℝ)) := by
      rw [hl]; unfold signB lengthScale; norm_num
    rw [hl', one_div, Real.log_inv, Real.log_rpow hNpos]
    nlinarith [hlogN, hbp1]
  · have hb0 : 0 < row.bPrime := by
      have h := (s2_row_h_lt_b hrow).2
      have hh := s2_row_h_nonneg hrow
      exact lt_of_le_of_lt hh h
    have hbpos : 0 < (row.bPrime : ℝ) := by exact_mod_cast hb0
    have hbp1 : (row.bPrime : ℝ) ≤ 1 := by exact_mod_cast hb.2
    have hl' : lval = (N : ℝ) ^ (-(row.bPrime : ℝ)) := by
      rw [hl]; unfold signBPrime lengthScale; norm_num
    rw [hl', one_div, Real.log_inv, Real.log_rpow hNpos]
    nlinarith [hlogN, hbp1]

/-- `1 + p = (2-d)/(1-d)` on the two rows. -/
lemma s2_one_add_predictionP {row : ScalesRow} (hrow : IsSignScaleRow row) :
    1 + predictionP row = (2 - (row.d : ℝ)) / (1 - (row.d : ℝ)) := by
  have hd := (s2_row_d_nonneg_and_lt_half hrow).2
  unfold predictionP
  have h1 : (1 : ℝ) - (row.d : ℝ) ≠ 0 := by linarith
  field_simp [h1]
  ring

/-- Exact scale identity `l = h θ^{(2-d)/(1-d)}` for a valid radius. -/
lemma s2_lval_eq_h_theta_rpow {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ}
    (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (hlh : lval < signH row N) :
    lval = signH row N *
      predictionTheta row N lval ^ ((2 - (row.d : ℝ)) / (1 - (row.d : ℝ))) := by
  have hhpos : 0 < signH row N := s2_signH_pos row hN
  have h := s2_div_h_eq_theta_rpow hrow N hl hhpos
  rw [s2_one_add_predictionP hrow] at h
  rw [div_eq_iff hhpos.ne'] at h
  calc lval = predictionTheta row N lval ^ ((2 - (row.d : ℝ)) / (1 - (row.d : ℝ))) *
        signH row N := h
    _ = signH row N *
        predictionTheta row N lval ^ ((2 - (row.d : ℝ)) / (1 - (row.d : ℝ))) := by ring

/-- Comparability of `B_l(W)` when the two speed norms are within a factor `2`,
provided the larger norm is at least `θ_l`. -/
lemma s2_radius_comparable {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ}
    (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (hlh : lval < signH row N)
    {Uvec rvec : Pos} {U r : ℝ} (hUnorm : ‖Uvec‖ = U) (hrnorm : ‖rvec‖ = r)
    (hUθ : predictionTheta row N lval ≤ U)
    (hr1 : U / 2 ≤ r) (hr2 : r ≤ 2 * U) :
    predictionRadius row N lval Uvec / 16 ≤ predictionRadius row N lval rvec := by
  have hθ0 : 0 < predictionTheta row N lval := s2_predictionTheta_pos row hN hl
  have hθ1 : predictionTheta row N lval ≤ 1 :=
    (s2_predictionTheta_lt_one hrow hN hl hlh).le
  have hp0 : 0 < predictionP row := s2_predictionP_pos hrow
  have hp2 : predictionP row ≤ 2 := s2_predictionP_le_two hrow
  have hU0 : 0 < U := lt_of_lt_of_le hθ0 hUθ
  have hrpos : 0 < r := by linarith
  have hρU : 0 < predictionRho row N lval Uvec :=
    predictionRho_pos row N lval Uvec hθ0
  have hρr : 0 < predictionRho row N lval rvec :=
    predictionRho_pos row N lval rvec hθ0
  have hρsq_le : predictionRho row N lval rvec ^ 2 ≤
      16 * predictionRho row N lval Uvec ^ 2 := by
    have hsqr := s2_predictionRho_sq row N lval rvec
    have hsqu := s2_predictionRho_sq row N lval Uvec
    rw [hsqr, hsqu, hUnorm, hrnorm]
    have hθ2U : predictionTheta row N lval ^ 2 ≤ U ^ 2 := by
      have := pow_le_pow_left₀ hθ0.le hUθ 2
      simpa using this
    by_cases hUne : U ≤ 1
    · have hdenr : 1 ≤ 1 + r ^ 2 := by nlinarith [sq_nonneg r]
      have hnumr : predictionTheta row N lval ^ 2 + r ^ 2 ≤ 5 * U ^ 2 := by
        nlinarith [hθ2U, hr2, sq_nonneg r, sq_nonneg U]
      have hfracr : (predictionTheta row N lval ^ 2 + r ^ 2) / (1 + r ^ 2)
          ≤ predictionTheta row N lval ^ 2 + r ^ 2 := by
        rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 + r ^ 2)]
        nlinarith [sq_nonneg r, sq_nonneg (predictionTheta row N lval)]
      have hU2le1 : U ^ 2 ≤ 1 := by nlinarith [sq_nonneg U, hUne]
      have hU4 : U ^ 2 * U ^ 2 ≤ U ^ 2 := by
        simpa using mul_le_mul_of_nonneg_right hU2le1 (sq_nonneg U)
      have hfracu : (predictionTheta row N lval ^ 2 + U ^ 2) / (1 + U ^ 2)
          ≥ U ^ 2 / 2 := by
        rw [ge_iff_le, le_div_iff₀ (by positivity : (0 : ℝ) < 1 + U ^ 2)]
        nlinarith [hθ2U, hU4, sq_nonneg U]
      have hFracU_nonneg : 0 ≤ (predictionTheta row N lval ^ 2 + U ^ 2) / (1 + U ^ 2) := by
        positivity
      have : predictionTheta row N lval ^ 2 + r ^ 2 ≤ 10 *
          ((predictionTheta row N lval ^ 2 + U ^ 2) / (1 + U ^ 2)) := by
        nlinarith [hfracu, hnumr, sq_nonneg U]
      linarith [hfracr, this, hFracU_nonneg]
    · have hUge : 1 ≤ U := le_of_not_ge hUne
      have hdenr : 0 < 1 + r ^ 2 := by positivity
      have hfracr : (predictionTheta row N lval ^ 2 + r ^ 2) / (1 + r ^ 2) ≤ 1 := by
        rw [div_le_one hdenr]
        nlinarith [hθ1, sq_nonneg r, hθ0]
      have hfracu : (predictionTheta row N lval ^ 2 + U ^ 2) / (1 + U ^ 2)
          ≥ 1 / 2 := by
        rw [ge_iff_le, le_div_iff₀ (by positivity : (0 : ℝ) < 1 + U ^ 2)]
        nlinarith [hθ2U, hUge, sq_nonneg U]
      nlinarith [hfracr, hfracu]
  have hρsq_pos : 0 ≤ predictionRho row N lval rvec ^ 2 := sq_nonneg _
  have hratio_le : predictionRho row N lval rvec ≤ 4 * predictionRho row N lval Uvec := by
    have h1 : predictionRho row N lval rvec ^ 2 ≤ (4 * predictionRho row N lval Uvec) ^ 2 := by
      nlinarith [hρsq_le, sq_nonneg (predictionRho row N lval Uvec)]
    exact (sq_le_sq₀ (le_of_lt hρr) (by positivity)).mp h1
  -- compare radii
  unfold predictionRadius
  have hrhoU_le1 : predictionRho row N lval Uvec ≤ 1 :=
    (s2_predictionRho_bounds row N lval Uvec hθ0 hθ1).2
  have hratio_pos : 0 < predictionRho row N lval rvec / predictionRho row N lval Uvec :=
    div_pos hρr hρU
  have hratio_div_le : predictionRho row N lval rvec / predictionRho row N lval Uvec ≤ 4 := by
    rw [div_le_iff₀ hρU]; linarith
  have hpow : (predictionRho row N lval rvec / predictionRho row N lval Uvec) ^
      (-predictionP row) ≥ (1 / 16 : ℝ) := by
    have h4 : (4 : ℝ) ^ (-predictionP row) ≤
        (predictionRho row N lval rvec / predictionRho row N lval Uvec) ^ (-predictionP row) :=
      Real.rpow_le_rpow_of_nonpos hratio_pos hratio_div_le
        (by linarith : -predictionP row ≤ 0)
    have h4ge : (1 / 16 : ℝ) ≤ (4 : ℝ) ^ (-predictionP row) := by
      have hbase : (1 : ℝ) ≤ 4 := by norm_num
      have hexp : (-2 : ℝ) ≤ -predictionP row := by linarith
      have h := Real.rpow_le_rpow_of_exponent_le hbase hexp
      have h' : (4 : ℝ) ^ (-2 : ℝ) ≤ 4 ^ (-predictionP row) := by simpa using h
      have h16 : (4 : ℝ) ^ (-2 : ℝ) = (1 / 16 : ℝ) := by
        norm_num [Real.rpow_neg, Real.rpow_natCast]
      rwa [h16] at h' 
    linarith
  have hsplit : predictionRho row N lval rvec ^ (-predictionP row) =
      (predictionRho row N lval rvec / predictionRho row N lval Uvec) ^ (-predictionP row) *
        predictionRho row N lval Uvec ^ (-predictionP row) := by
    have hq : predictionRho row N lval rvec =
        (predictionRho row N lval rvec / predictionRho row N lval Uvec) *
          predictionRho row N lval Uvec := by
      field_simp [hρU.ne']
    conv_lhs => rw [hq]
    rw [Real.mul_rpow hratio_pos.le hρU.le]
  calc lval * predictionRho row N lval Uvec ^ (-predictionP row) / 16
      = lval * predictionRho row N lval Uvec ^ (-predictionP row) * (1 / 16 : ℝ) := by ring
    _ ≤ lval * predictionRho row N lval Uvec ^ (-predictionP row) *
          (predictionRho row N lval rvec / predictionRho row N lval Uvec) ^ (-predictionP row) := by
        gcongr
    _ = lval * predictionRho row N lval rvec ^ (-predictionP row) := by
        rw [hsplit]; ring


/-- The scale `h = N^{-x}` tends to zero along the two rows. -/
lemma s2_signH_tendsto_zero {row : ScalesRow} (hrow : IsSignScaleRow row) :
    Tendsto (fun N : ℕ => signH row N) atTop (𝓝 0) := by
  have hrowh : 0 < row.h := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hpos : 0 < (row.h : ℝ) := by exact_mod_cast hrowh
  have hreal : Tendsto (fun x : ℝ => x ^ (-(row.h : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop hpos
  have hnat : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hcomp := hreal.comp hnat
  simpa [Function.comp_def, signH, lengthScale] using hcomp


/-- Exact identity `l = h θ^{1+p}` for a valid radius. -/
lemma s2_lval_eq_h_theta_one_add_p {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ}
    (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (hlh : lval < signH row N) :
    lval = signH row N * predictionTheta row N lval ^ (1 + predictionP row) := by
  have hhpos : 0 < signH row N := s2_signH_pos row hN
  have h := s2_div_h_eq_theta_rpow hrow N hl hhpos
  rw [div_eq_iff hhpos.ne'] at h
  calc lval = predictionTheta row N lval ^ (1 + predictionP row) * signH row N := h
    _ = signH row N * predictionTheta row N lval ^ (1 + predictionP row) := by ring

end RieszChaos
