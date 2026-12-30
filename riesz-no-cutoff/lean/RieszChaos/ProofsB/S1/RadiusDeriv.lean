module

public import RieszChaos.Estimates.SignDefsPart1
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import RieszChaos.ProofsB.S1.Scale

/-!
# Derivative bounds for the velocity-dependent radius `B_l(W)`

The scalar function `g(s) = l ((θ_l² + s)/(1 + s))^{-p/2}` represents
`B_l(W)` at `s = |W|²`; its first two derivatives give the transition
costs `B_l/ρ_l` and `B_l/ρ_l²` of TeX 1432-1436.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace Matrix BigOperators

namespace RieszChaos

/-- Scalar representation of `B_l(W) = l ρ_l(W)^{-p}` as a function of `s = |W|²`. -/
noncomputable def predScalar (row : ScalesRow) (N : ℕ) (lval : ℝ) (s : ℝ) : ℝ :=
  lval * (((predictionTheta row N lval ^ 2 + s) / (1 + s)) ^ (-(predictionP row) / 2))

lemma predScalar_pos (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (s : ℝ) (hs : 0 ≤ s) : 0 < predScalar row N lval s := by
  unfold predScalar
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hu : 0 < (predictionTheta row N lval ^ 2 + s) / (1 + s) := by positivity
  positivity

lemma predictionRadius_eq_predScalar (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : 0 < lval) (W : Pos) :
    predictionRadius row N lval W = predScalar row N lval (‖W‖ ^ 2) := by
  unfold predictionRadius predictionRho predScalar
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hu : 0 ≤ (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) / (1 + ‖W‖ ^ 2) := by positivity
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hu]
  congr 2
  ring

lemma predScalar_eq_rpow_theta (row : ScalesRow) (N : ℕ) (lval s : ℝ) :
    predScalar row N lval s =
      lval * ((predictionTheta row N lval ^ 2 + s) / (1 + s)) ^ (-(predictionP row) / 2) := rfl

/-- The explicit first derivative `g'(s)`. -/
noncomputable def predScalarDeriv (row : ScalesRow) (N : ℕ) (lval s : ℝ) : ℝ :=
  -(predictionP row / 2) * predScalar row N lval s *
    (1 - predictionTheta row N lval ^ 2) /
    ((1 + s) * (predictionTheta row N lval ^ 2 + s))

lemma hasDerivAt_predScalar (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : 0 < lval) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (predScalar row N lval) (predScalarDeriv row N lval s) s := by
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hden_pos : 0 < 1 + s := by linarith
  have hnum_pos : 0 < predictionTheta row N lval ^ 2 + s := by positivity
  have hu_pos : 0 < (predictionTheta row N lval ^ 2 + s) / (1 + s) :=
    div_pos hnum_pos hden_pos
  have hnum : HasDerivAt (fun r : ℝ => predictionTheta row N lval ^ 2 + r) 1 s := by
    have h := (hasDerivAt_id s).const_add (predictionTheta row N lval ^ 2)
    simpa using h
  have hden : HasDerivAt (fun r : ℝ => 1 + r) 1 s := by
    have h := (hasDerivAt_id s).const_add (1 : ℝ)
    simpa using h
  have hu_deriv : HasDerivAt
      (fun r : ℝ => (predictionTheta row N lval ^ 2 + r) / (1 + r))
      ((1 - predictionTheta row N lval ^ 2) / (1 + s) ^ 2) s := by
    have hdiv := hnum.div hden hden_pos.ne'
    convert hdiv using 1
    ring
  have hpow : HasDerivAt
      (fun r : ℝ => ((predictionTheta row N lval ^ 2 + r) / (1 + r)) ^ (-(predictionP row) / 2))
      ((-(predictionP row) / 2) *
        ((predictionTheta row N lval ^ 2 + s) / (1 + s)) ^ (-(predictionP row) / 2 - 1) *
        ((1 - predictionTheta row N lval ^ 2) / (1 + s) ^ 2)) s := by
    have h := hu_deriv.rpow_const (p := -(predictionP row) / 2) (Or.inl hu_pos.ne')
    convert h using 1
    ring
  have hmul := hpow.const_mul lval
  convert hmul using 1
  · ext r
    rfl
  · unfold predScalarDeriv predScalar
    have hpow_split :
        ((predictionTheta row N lval ^ 2 + s) / (1 + s)) ^ (-(predictionP row) / 2 - 1) =
          ((predictionTheta row N lval ^ 2 + s) / (1 + s)) ^ (-(predictionP row) / 2) *
            (((predictionTheta row N lval ^ 2 + s) / (1 + s))⁻¹) := by
      have h := Real.rpow_add hu_pos (-(predictionP row) / 2) (-1 : ℝ)
      rw [show -(predictionP row) / 2 - 1 = -(predictionP row) / 2 + (-1 : ℝ) by ring,
        h, Real.rpow_neg_one]
    rw [hpow_split]
    have hden2 : (1 + s) * (predictionTheta row N lval ^ 2 + s) ≠ 0 := by positivity
    field_simp [hu_pos.ne', hden_pos.ne', hnum_pos.ne', hden2]


/-- The explicit second derivative `g''(s)`. -/
noncomputable def predScalarDeriv2 (row : ScalesRow) (N : ℕ) (lval s : ℝ) : ℝ :=
  (predictionP row / 2) * predScalar row N lval s *
    (1 - predictionTheta row N lval ^ 2) *
    ((predictionP row / 2) * (1 - predictionTheta row N lval ^ 2) +
      (1 + predictionTheta row N lval ^ 2 + 2 * s)) /
    (((1 + s) * (predictionTheta row N lval ^ 2 + s)) ^ 2)

lemma hasDerivAt_predScalarDeriv (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : 0 < lval) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (predScalarDeriv row N lval) (predScalarDeriv2 row N lval s) s := by
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  set θ2 : ℝ := predictionTheta row N lval ^ 2 with hθ2
  set q : ℝ := predictionP row / 2 with hq
  set Δ : ℝ := 1 - θ2 with hΔ
  have hden_pos : 0 < 1 + s := by linarith
  have hnum_pos : 0 < θ2 + s := by positivity
  have hDpos : 0 < (1 + s) * (θ2 + s) := mul_pos hden_pos hnum_pos
  set D : ℝ → ℝ := fun r => (1 + r) * (θ2 + r) with hDdef
  have hD : HasDerivAt D (1 + θ2 + 2 * s) s := by
    have h1 : HasDerivAt (fun r : ℝ => 1 + r) 1 s := by
      have := (hasDerivAt_id s).const_add (1 : ℝ)
      simpa using this
    have h2 : HasDerivAt (fun r : ℝ => θ2 + r) 1 s := by
      have := (hasDerivAt_id s).const_add θ2
      simpa using this
    have hmul := h1.mul h2
    convert hmul using 1
    ring
  have hDne : D s ≠ 0 := hDpos.ne'
  have hInv : HasDerivAt (fun r => (D r)⁻¹) (-(1 + θ2 + 2 * s) / (D s) ^ 2) s := by
    have h := hD.inv hDne
    convert h using 1
  have hL : HasDerivAt (fun r => (-(q * Δ)) * (D r)⁻¹)
      ((q * Δ) * (1 + θ2 + 2 * s) / (D s) ^ 2) s := by
    have h := hInv.const_mul (-(q * Δ))
    convert h using 1
    ring
  have hprod := (hasDerivAt_predScalar row hN hl hs).mul hL
  convert hprod using 1
  · funext r
    unfold predScalarDeriv
    simp only [Pi.mul_apply, hq, hΔ, hDdef, hθ2]
    field_simp
  · unfold predScalarDeriv2 predScalarDeriv
    simp only [hq, hΔ, hDdef, hθ2]
    have hD0 : (1 + s) * (predictionTheta row N lval ^ 2 + s) ≠ 0 := by positivity
    field_simp [hD0]

/-- Chain rule: `fderiv B_l(W) v = 2 g'(|W|²) ⟪W, v⟫`. -/
lemma predictionRadius_fderiv_apply (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : 0 < lval) (W v : Pos) :
    fderiv ℝ (predictionRadius row N lval) W v =
      (2 * predScalarDeriv row N lval (‖W‖ ^ 2)) * ⟪W, v⟫_ℝ := by
  have hEq : predictionRadius row N lval =
      fun W : Pos => predScalar row N lval (‖W‖ ^ 2) := by
    funext W; exact predictionRadius_eq_predScalar row hN hl W
  rw [hEq]
  have hs : HasFDerivAt (fun W : Pos => ‖W‖ ^ 2)
      (2 • innerSL ℝ W) W := by
    simpa using (hasStrictFDerivAt_norm_sq W).hasFDerivAt
  have hderivScalar : HasDerivAt (predScalar row N lval)
      (predScalarDeriv row N lval (‖W‖ ^ 2)) (‖W‖ ^ 2) := by
    apply hasDerivAt_predScalar row hN hl (by positivity)
  have hcomp := hderivScalar.hasFDerivAt.comp W hs
  change fderiv ℝ (predScalar row N lval ∘ fun W : Pos => ‖W‖ ^ 2) W v = _
  rw [hcomp.fderiv]
  simp [innerSL_apply_apply]
  ring


/-- Elementary algebra: `|W| * ρ_l(W) ≤ (1+|W|²)(θ_l²+|W|²)`. -/
lemma predictionRho_mul_norm_le_denom (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : 0 < lval) (W : Pos) :
    ‖W‖ * predictionRho row N lval W ≤
      (1 + ‖W‖ ^ 2) * (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) := by
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  set θ : ℝ := predictionTheta row N lval with hθdef
  set r : ℝ := ‖W‖ with hrdef
  have hρpos : 0 < predictionRho row N lval W :=
    predictionRho_pos row N lval W hθpos
  have hden : 0 < 1 + r ^ 2 := by positivity
  have hsum : 0 < θ ^ 2 + r ^ 2 := by positivity
  have hsq : (r * predictionRho row N lval W) ^ 2 ≤
      ((1 + r ^ 2) * (θ ^ 2 + r ^ 2)) ^ 2 := by
    have hρsq : predictionRho row N lval W ^ 2 = (θ ^ 2 + r ^ 2) / (1 + r ^ 2) := by
      simpa [hrdef, hθdef] using predictionRho_sq row N lval W
    rw [mul_pow, hρsq, ← mul_div_assoc]
    rw [div_le_iff₀ hden]
    have h1 : r ^ 2 ≤ θ ^ 2 + r ^ 2 := by nlinarith [sq_nonneg θ]
    have h2 : (1 : ℝ) ≤ (1 + r ^ 2) ^ 3 := by
      have h1r : (1 : ℝ) ≤ 1 + r ^ 2 := by linarith [sq_nonneg r]
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) h1r 3
      simpa using this
    have h3 : r ^ 2 ≤ (1 + r ^ 2) ^ 3 * (θ ^ 2 + r ^ 2) :=
      le_trans h1 (le_mul_of_one_le_left hsum.le h2)
    calc r ^ 2 * (θ ^ 2 + r ^ 2)
        ≤ ((1 + r ^ 2) ^ 3 * (θ ^ 2 + r ^ 2)) * (θ ^ 2 + r ^ 2) := by
          gcongr
      _ = ((1 + r ^ 2) * (θ ^ 2 + r ^ 2)) ^ 2 * (1 + r ^ 2) := by ring
  exact le_of_sq_le_sq hsq (by positivity)

/-- Bound `2 |g'(|W|²)| |W| ρ_l(W) ≤ p B_l(W)`. -/
lemma predScalarDeriv_abs_mul_norm_mul_rho_le (row : ScalesRow) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N) (W : Pos) :
    |predScalarDeriv row N lval (‖W‖ ^ 2)| * ‖W‖ *
        predictionRho row N lval W ≤
      (predictionP row / 2) * predictionRadius row N lval W := by
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hθ1 : predictionTheta row N lval ≤ 1 := predictionTheta_le_one_s1 hd hN hl hlh
  have hBpos : 0 < predictionRadius row N lval W := predictionRadius_pos row hN hl W
  have hDpos : 0 < (1 + ‖W‖ ^ 2) *
      (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) := by positivity
  have hp_pos : 0 < predictionP row / 2 := by
    have := predictionP_pos_s1 hd; positivity
  have hΔ2 : |1 - predictionTheta row N lval ^ 2| ≤ 1 := by
    have hθ2 : 0 ≤ predictionTheta row N lval ^ 2 := by positivity
    have hθ2le : predictionTheta row N lval ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg (predictionTheta row N lval)]
    rw [abs_le]; constructor <;> linarith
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
  have hratio := predictionRho_mul_norm_le_denom row hN hl W
  have hmul := mul_le_mul hderiv_bound hratio
    (mul_nonneg (norm_nonneg _) (predictionRho_pos row N lval W hθpos).le)
    (div_nonneg (mul_nonneg hp_pos.le hBpos.le) hDpos.le)
  calc |predScalarDeriv row N lval (‖W‖ ^ 2)| * ‖W‖ * predictionRho row N lval W
      = |predScalarDeriv row N lval (‖W‖ ^ 2)| * (‖W‖ * predictionRho row N lval W) := by
        ring
    _ ≤ ((predictionP row / 2) * predictionRadius row N lval W /
          ((1 + ‖W‖ ^ 2) * (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2))) *
          ((1 + ‖W‖ ^ 2) * (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2)) := hmul
    _ = (predictionP row / 2) * predictionRadius row N lval W := by
        field_simp [hDpos.ne']

/-- Bound `2 |g'(|W|²)| |W|² ≤ p B_l(W)`. -/
lemma predScalarDeriv_abs_mul_norm_sq_le (row : ScalesRow) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N) (W : Pos) :
    |predScalarDeriv row N lval (‖W‖ ^ 2)| * ‖W‖ ^ 2 ≤
      (predictionP row / 2) * predictionRadius row N lval W := by
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hθ1 : predictionTheta row N lval ≤ 1 := predictionTheta_le_one_s1 hd hN hl hlh
  have hBpos : 0 < predictionRadius row N lval W := predictionRadius_pos row hN hl W
  have hDpos : 0 < (1 + ‖W‖ ^ 2) *
      (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) := by positivity
  have hp_pos : 0 < predictionP row / 2 := by
    have := predictionP_pos_s1 hd; positivity
  have hΔ2 : |1 - predictionTheta row N lval ^ 2| ≤ 1 := by
    have hθ2 : 0 ≤ predictionTheta row N lval ^ 2 := by positivity
    have hθ2le : predictionTheta row N lval ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg (predictionTheta row N lval)]
    rw [abs_le]; constructor <;> linarith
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
  have hratio : ‖W‖ ^ 2 / ((1 + ‖W‖ ^ 2) *
      (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2)) ≤ 1 := by
    have hsum : ‖W‖ ^ 2 ≤ predictionTheta row N lval ^ 2 + ‖W‖ ^ 2 := by
      nlinarith [sq_nonneg (predictionTheta row N lval)]
    have hden2 : 0 < predictionTheta row N lval ^ 2 + ‖W‖ ^ 2 := by positivity
    calc ‖W‖ ^ 2 / ((1 + ‖W‖ ^ 2) * (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2))
        = (‖W‖ ^ 2 / (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2)) * (1 + ‖W‖ ^ 2)⁻¹ := by
          field_simp
      _ ≤ 1 * 1 := by
          gcongr
          · exact (div_le_one hden2).mpr hsum
          · rw [inv_le_one₀ (by positivity)]
            linarith [sq_nonneg ‖W‖]
      _ = 1 := by norm_num
  have hmul : |predScalarDeriv row N lval (‖W‖ ^ 2)| * ‖W‖ ^ 2 ≤
      ((predictionP row / 2) * predictionRadius row N lval W /
        ((1 + ‖W‖ ^ 2) * (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2))) *
        ((1 + ‖W‖ ^ 2) * (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2)) := by
    have hratio' : ‖W‖ ^ 2 ≤ (1 + ‖W‖ ^ 2) *
        (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) :=
      (div_le_one hDpos).mp hratio
    exact mul_le_mul hderiv_bound hratio' (by positivity)
      (div_nonneg (mul_nonneg hp_pos.le hBpos.le) hDpos.le)
  calc |predScalarDeriv row N lval (‖W‖ ^ 2)| * ‖W‖ ^ 2
      ≤ ((predictionP row / 2) * predictionRadius row N lval W /
          ((1 + ‖W‖ ^ 2) * (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2))) *
          ((1 + ‖W‖ ^ 2) * (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2)) := hmul
    _ = (predictionP row / 2) * predictionRadius row N lval W := by
        field_simp [hDpos.ne']

end RieszChaos
