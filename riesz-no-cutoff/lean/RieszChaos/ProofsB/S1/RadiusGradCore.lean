module

public import RieszChaos.ProofsB.S1.RadiusDeriv

/-!
# Second derivative bounds and gradient of `B_l`
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace Matrix BigOperators

namespace RieszChaos

/-- Bound `|g'(|W|²)| ρ_l(W)² ≤ (p/2) B_l(W)`. -/
lemma predScalarDeriv_abs_mul_rho_sq_le (row : ScalesRow) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N) (W : Pos) :
    |predScalarDeriv row N lval (‖W‖ ^ 2)| * predictionRho row N lval W ^ 2 ≤
      (predictionP row / 2) * predictionRadius row N lval W := by
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hθ1 : predictionTheta row N lval ≤ 1 := predictionTheta_le_one_s1 hd hN hl hlh
  have hBpos : 0 < predictionRadius row N lval W := predictionRadius_pos row hN hl W
  have hDpos : 0 < (1 + ‖W‖ ^ 2) *
      (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) := by positivity
  have hp_pos : 0 < predictionP row / 2 := by have := predictionP_pos_s1 hd; positivity
  have hΔ2 : |1 - predictionTheta row N lval ^ 2| ≤ 1 := by
    have hθ2le : predictionTheta row N lval ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg (predictionTheta row N lval)]
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (predictionTheta row N lval)]
  have hderiv_bound : |predScalarDeriv row N lval (‖W‖ ^ 2)| ≤
      (predictionP row / 2) * predictionRadius row N lval W /
        ((1 + ‖W‖ ^ 2) * (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2)) := by
    unfold predScalarDeriv
    rw [← predictionRadius_eq_predScalar row hN hl W]
    rw [abs_div, abs_mul, abs_mul, abs_neg, abs_of_pos hp_pos,
      abs_of_pos hBpos, abs_of_pos hDpos]
    have hnumle : (predictionP row / 2) * predictionRadius row N lval W *
        |1 - predictionTheta row N lval ^ 2| ≤
        (predictionP row / 2) * predictionRadius row N lval W * 1 :=
      mul_le_mul_of_nonneg_left hΔ2 (mul_nonneg hp_pos.le hBpos.le)
    simpa using div_le_div_of_nonneg_right hnumle hDpos.le
  have hρsq := predictionRho_sq row N lval W
  have hden : 0 < 1 + ‖W‖ ^ 2 := by positivity
  have hsum : 0 < predictionTheta row N lval ^ 2 + ‖W‖ ^ 2 := by positivity
  have hratio : predictionRho row N lval W ^ 2 ≤
      (1 + ‖W‖ ^ 2) * (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) := by
    rw [hρsq, div_le_iff₀ hden]
    have h1r : (1 : ℝ) ≤ (1 + ‖W‖ ^ 2) ^ 2 := by
      have h1 : (1 : ℝ) ≤ 1 + ‖W‖ ^ 2 := by linarith [sq_nonneg ‖W‖]
      nlinarith
    calc predictionTheta row N lval ^ 2 + ‖W‖ ^ 2
        = 1 * (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) := by ring
      _ ≤ (1 + ‖W‖ ^ 2) ^ 2 * (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) :=
          mul_le_mul_of_nonneg_right h1r hsum.le
      _ = (1 + ‖W‖ ^ 2) * (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) *
            (1 + ‖W‖ ^ 2) := by ring
  have hmul := mul_le_mul hderiv_bound hratio
    (by positivity) (div_nonneg (mul_nonneg hp_pos.le hBpos.le) hDpos.le)
  calc |predScalarDeriv row N lval (‖W‖ ^ 2)| * predictionRho row N lval W ^ 2
      ≤ ((predictionP row / 2) * predictionRadius row N lval W /
          ((1 + ‖W‖ ^ 2) * (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2))) *
          ((1 + ‖W‖ ^ 2) * (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2)) := hmul
    _ = (predictionP row / 2) * predictionRadius row N lval W := by
        field_simp [hDpos.ne']

/-- Core bound on the second scalar derivative `g''(s)`. -/
lemma predScalarDeriv2_abs_le (row : ScalesRow) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N) {s : ℝ} (hs : 0 ≤ s) :
    |predScalarDeriv2 row N lval s| ≤
      (predictionP row / 2 * (predictionP row / 2 + 2)) *
        predScalar row N lval s /
        ((1 + s) * (predictionTheta row N lval ^ 2 + s) ^ 2) := by
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hθ1 : predictionTheta row N lval ≤ 1 := predictionTheta_le_one_s1 hd hN hl hlh
  have hθ2le : predictionTheta row N lval ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (predictionTheta row N lval)]
  have hΔ0 : 0 ≤ 1 - predictionTheta row N lval ^ 2 := by linarith
  have hΔ1 : 1 - predictionTheta row N lval ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (predictionTheta row N lval)]
  have hqpos : 0 < predictionP row / 2 := by
    have := predictionP_pos_s1 hd; positivity
  have hden : 0 < 1 + s := by linarith
  have hsum : 0 < predictionTheta row N lval ^ 2 + s := by positivity
  have hBpos : 0 < predScalar row N lval s := predScalar_pos row hN hl s hs
  have hinner0 : 0 ≤ (predictionP row / 2) * (1 - predictionTheta row N lval ^ 2) +
      (1 + predictionTheta row N lval ^ 2 + 2 * s) := by
    nlinarith [sq_nonneg (predictionTheta row N lval), hqpos]
  have hinner_le : (predictionP row / 2) * (1 - predictionTheta row N lval ^ 2) +
      (1 + predictionTheta row N lval ^ 2 + 2 * s) ≤
      (predictionP row / 2 + 2) * (1 + s) := by
    nlinarith [sq_nonneg (predictionTheta row N lval), hqpos]
  have hnonneg : 0 ≤ (predictionP row / 2) * predScalar row N lval s *
      (1 - predictionTheta row N lval ^ 2) *
      ((predictionP row / 2) * (1 - predictionTheta row N lval ^ 2) +
        (1 + predictionTheta row N lval ^ 2 + 2 * s)) := by
    have hq0 : 0 ≤ predictionP row / 2 := hqpos.le
    have h1 : 0 ≤ (predictionP row / 2) * predScalar row N lval s :=
      mul_nonneg hq0 hBpos.le
    have h2 : 0 ≤ (predictionP row / 2) * predScalar row N lval s *
        (1 - predictionTheta row N lval ^ 2) :=
      mul_nonneg h1 hΔ0
    exact mul_nonneg h2 hinner0
  unfold predScalarDeriv2
  rw [abs_div, abs_of_nonneg hnonneg, abs_of_pos (by positivity)]
  have hnumle : (predictionP row / 2) * predScalar row N lval s *
      (1 - predictionTheta row N lval ^ 2) *
      ((predictionP row / 2) * (1 - predictionTheta row N lval ^ 2) +
        (1 + predictionTheta row N lval ^ 2 + 2 * s)) ≤
      (predictionP row / 2 + 2) * (1 + s) *
        ((predictionP row / 2) * predScalar row N lval s *
          (1 - predictionTheta row N lval ^ 2)) := by
    have h0 : 0 ≤ (predictionP row / 2) * predScalar row N lval s *
        (1 - predictionTheta row N lval ^ 2) := by
      exact mul_nonneg (mul_nonneg hqpos.le hBpos.le) hΔ0
    calc (predictionP row / 2) * predScalar row N lval s *
          (1 - predictionTheta row N lval ^ 2) *
          ((predictionP row / 2) * (1 - predictionTheta row N lval ^ 2) +
            (1 + predictionTheta row N lval ^ 2 + 2 * s))
        ≤ (predictionP row / 2) * predScalar row N lval s *
            (1 - predictionTheta row N lval ^ 2) *
            ((predictionP row / 2 + 2) * (1 + s)) :=
          mul_le_mul_of_nonneg_left hinner_le h0
      _ = (predictionP row / 2 + 2) * (1 + s) *
            ((predictionP row / 2) * predScalar row N lval s *
              (1 - predictionTheta row N lval ^ 2)) := by ring
  calc (predictionP row / 2) * predScalar row N lval s *
        (1 - predictionTheta row N lval ^ 2) *
        ((predictionP row / 2) * (1 - predictionTheta row N lval ^ 2) +
          (1 + predictionTheta row N lval ^ 2 + 2 * s)) /
        ((1 + s) * (predictionTheta row N lval ^ 2 + s)) ^ 2
      ≤ ((predictionP row / 2 + 2) * (1 + s) *
            ((predictionP row / 2) * predScalar row N lval s *
              (1 - predictionTheta row N lval ^ 2))) /
          ((1 + s) * (predictionTheta row N lval ^ 2 + s)) ^ 2 := by
        exact div_le_div_of_nonneg_right hnumle (by positivity)
    _ ≤ ((predictionP row / 2 + 2) * (1 + s) *
            ((predictionP row / 2) * predScalar row N lval s * 1)) /
          ((1 + s) * (predictionTheta row N lval ^ 2 + s)) ^ 2 := by
        gcongr
    _ = (predictionP row / 2 * (predictionP row / 2 + 2)) *
          predScalar row N lval s /
          ((1 + s) * (predictionTheta row N lval ^ 2 + s) ^ 2) := by
        field_simp [hden.ne', hsum.ne']

/-- Bound `|g''(|W|²)| |W|² ρ_l(W)² ≤ C B_l(W)`. -/
lemma predScalarDeriv2_abs_mul_norm_sq_rho_sq_le (row : ScalesRow)
    (hd : (row.d : ℝ) < 1) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N) (W : Pos) :
    |predScalarDeriv2 row N lval (‖W‖ ^ 2)| * ‖W‖ ^ 2 *
        predictionRho row N lval W ^ 2 ≤
      (predictionP row / 2 * (predictionP row / 2 + 2)) *
        predictionRadius row N lval W := by
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hBpos : 0 < predictionRadius row N lval W := predictionRadius_pos row hN hl W
  have hs : 0 ≤ ‖W‖ ^ 2 := by positivity
  have hcore := predScalarDeriv2_abs_le row hd hN hl hlh hs
  rw [← predictionRadius_eq_predScalar row hN hl W] at hcore
  have hden : 0 < 1 + ‖W‖ ^ 2 := by positivity
  have hsum : 0 < predictionTheta row N lval ^ 2 + ‖W‖ ^ 2 := by positivity
  have hρsq := predictionRho_sq row N lval W
  have hq0 : 0 ≤ predictionP row / 2 * (predictionP row / 2 + 2) := by
    have := predictionP_pos_s1 hd; positivity
  set C : ℝ := predictionP row / 2 * (predictionP row / 2 + 2) with hC
  have hC_nonneg : 0 ≤ C := by rw [hC]; exact hq0
  set D : ℝ := (1 + ‖W‖ ^ 2) *
      (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) ^ 2 with hD
  have hDpos : 0 < D := by rw [hD]; positivity
  have hstep : |predScalarDeriv2 row N lval (‖W‖ ^ 2)| *
      (‖W‖ ^ 2 * predictionRho row N lval W ^ 2) ≤
      (C * predictionRadius row N lval W / D) *
        (‖W‖ ^ 2 * ((predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) /
          (1 + ‖W‖ ^ 2))) := by
    have hρeq : ‖W‖ ^ 2 * predictionRho row N lval W ^ 2 =
        ‖W‖ ^ 2 * ((predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) /
          (1 + ‖W‖ ^ 2)) := by rw [hρsq]
    have hcore' : |predScalarDeriv2 row N lval (‖W‖ ^ 2)| ≤
        C * predictionRadius row N lval W / D := by
      simpa [hC, hD] using hcore
    exact mul_le_mul hcore' (le_of_eq hρeq) (by positivity)
      (div_nonneg (mul_nonneg hC_nonneg hBpos.le) hDpos.le)
  have hratio_le : ‖W‖ ^ 2 * ((predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) /
      (1 + ‖W‖ ^ 2)) ≤ D := by
    rw [hD]
    have hL : ‖W‖ ^ 2 * ((predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) /
        (1 + ‖W‖ ^ 2)) =
        (‖W‖ ^ 2 * (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2)) /
          (1 + ‖W‖ ^ 2) := by ring
    rw [hL, div_le_iff₀ hden]
    have hsumge : ‖W‖ ^ 2 ≤ predictionTheta row N lval ^ 2 + ‖W‖ ^ 2 := by
      nlinarith [sq_nonneg (predictionTheta row N lval)]
    have h1r : (1 : ℝ) ≤ (1 + ‖W‖ ^ 2) ^ 2 := by
      have h1 : (1 : ℝ) ≤ 1 + ‖W‖ ^ 2 := by linarith [sq_nonneg ‖W‖]
      nlinarith
    have hbase : ‖W‖ ^ 2 ≤ (1 + ‖W‖ ^ 2) ^ 2 *
        (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) := by
      calc ‖W‖ ^ 2 ≤ predictionTheta row N lval ^ 2 + ‖W‖ ^ 2 := hsumge
        _ = 1 * (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) := by ring
        _ ≤ (1 + ‖W‖ ^ 2) ^ 2 * (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) :=
            mul_le_mul_of_nonneg_right h1r hsum.le
    calc ‖W‖ ^ 2 * (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2)
        ≤ ((1 + ‖W‖ ^ 2) ^ 2 * (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2)) *
            (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hbase hsum.le
      _ = (1 + ‖W‖ ^ 2) * (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) ^ 2 *
            (1 + ‖W‖ ^ 2) := by ring
  have hmul := mul_le_mul_of_nonneg_left hratio_le
    (div_nonneg (mul_nonneg hC_nonneg hBpos.le) hDpos.le)
  have hfin : (C * predictionRadius row N lval W / D) *
      (‖W‖ ^ 2 * ((predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) /
        (1 + ‖W‖ ^ 2))) ≤ C * predictionRadius row N lval W := by
    calc (C * predictionRadius row N lval W / D) *
          (‖W‖ ^ 2 * ((predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) /
            (1 + ‖W‖ ^ 2)))
        ≤ (C * predictionRadius row N lval W / D) * D := hmul
      _ = C * predictionRadius row N lval W := by field_simp [hDpos.ne']
  calc |predScalarDeriv2 row N lval (‖W‖ ^ 2)| * ‖W‖ ^ 2 *
        predictionRho row N lval W ^ 2
      = |predScalarDeriv2 row N lval (‖W‖ ^ 2)| *
          (‖W‖ ^ 2 * predictionRho row N lval W ^ 2) := by ring
    _ ≤ C * predictionRadius row N lval W := le_trans hstep hfin
    _ = (predictionP row / 2 * (predictionP row / 2 + 2)) *
          predictionRadius row N lval W := by rw [hC]

/-- Bound `|g''(|W|²)| |W|³ ρ_l(W) ≤ C B_l(W)`. -/
lemma predScalarDeriv2_abs_mul_norm_cube_rho_le (row : ScalesRow)
    (hd : (row.d : ℝ) < 1) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N) (W : Pos) :
    |predScalarDeriv2 row N lval (‖W‖ ^ 2)| * ‖W‖ ^ 3 *
        predictionRho row N lval W ≤
      (predictionP row / 2 * (predictionP row / 2 + 2)) *
        predictionRadius row N lval W := by
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hBpos : 0 < predictionRadius row N lval W := predictionRadius_pos row hN hl W
  have hs : 0 ≤ ‖W‖ ^ 2 := by positivity
  have hcore := predScalarDeriv2_abs_le row hd hN hl hlh hs
  rw [← predictionRadius_eq_predScalar row hN hl W] at hcore
  have hden : 0 < 1 + ‖W‖ ^ 2 := by positivity
  have hsum : 0 < predictionTheta row N lval ^ 2 + ‖W‖ ^ 2 := by positivity
  have hρpos : 0 < predictionRho row N lval W :=
    predictionRho_pos row N lval W hθpos
  have hρsq := predictionRho_sq row N lval W
  have hq0 : 0 ≤ predictionP row / 2 * (predictionP row / 2 + 2) := by
    have := predictionP_pos_s1 hd; positivity
  set C : ℝ := predictionP row / 2 * (predictionP row / 2 + 2) with hC
  have hC_nonneg : 0 ≤ C := by rw [hC]; exact hq0
  set D : ℝ := (1 + ‖W‖ ^ 2) *
      (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) ^ 2 with hD
  have hDpos : 0 < D := by rw [hD]; positivity
  have hsq_le : ‖W‖ ^ 3 * predictionRho row N lval W ≤ D := by
    rw [hD]
    have hleft_nn : 0 ≤ ‖W‖ ^ 3 * predictionRho row N lval W := by positivity
    have hDnn : 0 ≤ (1 + ‖W‖ ^ 2) *
        (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) ^ 2 := by positivity
    refine (sq_le_sq₀ hleft_nn hDnn).mp ?_
    rw [mul_pow, hρsq]
    have hnorm6 : (‖W‖ ^ 3) ^ 2 = (‖W‖ ^ 2) ^ 3 := by ring
    rw [hnorm6]
    have hbase : ‖W‖ ^ 2 ≤ (1 + ‖W‖ ^ 2) *
        (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) := by
      have h1 : (1 : ℝ) ≤ 1 + ‖W‖ ^ 2 := by linarith [sq_nonneg ‖W‖]
      have h2 : ‖W‖ ^ 2 ≤ predictionTheta row N lval ^ 2 + ‖W‖ ^ 2 := by
        nlinarith [sq_nonneg (predictionTheta row N lval)]
      calc ‖W‖ ^ 2 ≤ predictionTheta row N lval ^ 2 + ‖W‖ ^ 2 := h2
        _ = 1 * (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) := by ring
        _ ≤ (1 + ‖W‖ ^ 2) * (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) :=
            mul_le_mul_of_nonneg_right h1 hsum.le
    have hcube : (‖W‖ ^ 2) ^ 3 ≤
        ((1 + ‖W‖ ^ 2) * (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hbase 3
    have hstep := mul_le_mul_of_nonneg_right hcube
      (div_nonneg hsum.le hden.le)
    have heq : ((1 + ‖W‖ ^ 2) * (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2)) ^ 3 *
        ((predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) / (1 + ‖W‖ ^ 2)) =
        ((1 + ‖W‖ ^ 2) * (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) ^ 2) ^ 2 := by
      field_simp [hden.ne']
    exact le_trans hstep (le_of_eq heq)
  have hstep : |predScalarDeriv2 row N lval (‖W‖ ^ 2)| *
      (‖W‖ ^ 3 * predictionRho row N lval W) ≤
      (C * predictionRadius row N lval W / D) *
        (‖W‖ ^ 3 * predictionRho row N lval W) := by
    exact mul_le_mul_of_nonneg_right (by simpa [hC, hD] using hcore)
      (mul_nonneg (by positivity) hρpos.le)
  have hfin : (C * predictionRadius row N lval W / D) *
      (‖W‖ ^ 3 * predictionRho row N lval W) ≤ C * predictionRadius row N lval W := by
    calc (C * predictionRadius row N lval W / D) *
          (‖W‖ ^ 3 * predictionRho row N lval W)
        ≤ (C * predictionRadius row N lval W / D) * D :=
          mul_le_mul_of_nonneg_left hsq_le (div_nonneg (mul_nonneg hC_nonneg hBpos.le) hDpos.le)
      _ = C * predictionRadius row N lval W := by field_simp [hDpos.ne']
  calc |predScalarDeriv2 row N lval (‖W‖ ^ 2)| * ‖W‖ ^ 3 *
        predictionRho row N lval W
      = |predScalarDeriv2 row N lval (‖W‖ ^ 2)| *
          (‖W‖ ^ 3 * predictionRho row N lval W) := by ring
    _ ≤ C * predictionRadius row N lval W := le_trans hstep hfin
    _ = (predictionP row / 2 * (predictionP row / 2 + 2)) *
          predictionRadius row N lval W := by rw [hC]


end RieszChaos
