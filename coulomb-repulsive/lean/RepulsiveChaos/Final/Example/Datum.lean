module

public import RepulsiveChaos.Setting.Law
public import CoulombCutoff.Infra.VP.NonVacuity
public import CoulombCutoff.Setting.Data

/-!
# The example datum is a short datum (FE4)

`exampleDensity = exampleShape / ∫ exampleShape`, `exampleShape z = exp (-exRoot z)` with
`exRoot z = √(1 + ‖z.1‖² + ‖z.2‖²)`. Helper lemmas: `exRoot` is smooth with explicit gradient,
`fderiv exRoot y v = (⟪y.1,v.1⟫ + ⟪y.2,v.2⟫) / exRoot y`.
-/

@[expose] public section

namespace RepulsiveChaos.FinalProofs

open MeasureTheory Set Filter
open scoped ENNReal

/-- The root `√(1 + ‖x‖² + ‖v‖²)` of the example shape. -/
noncomputable def exRoot (y : Phase) : ℝ := Real.sqrt (1 + ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2)

theorem exampleShape_eq_exp (y : Phase) : exampleShape y = Real.exp (-exRoot y) := rfl

theorem exRoot_pos (y : Phase) : 0 < exRoot y :=
  Real.sqrt_pos.2 (by positivity)

theorem one_le_exRoot (y : Phase) : 1 ≤ exRoot y := by
  have h := Real.abs_le_sqrt (x := 1) (y := 1 + ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2) (by
    have := sq_nonneg ‖y.1‖
    have := sq_nonneg ‖y.2‖
    norm_num; linarith)
  simpa [exRoot] using h

theorem norm_fst_le_exRoot (y : Phase) : ‖y.1‖ ≤ exRoot y :=
  le_trans (le_abs_self _) (Real.abs_le_sqrt (by
    have := sq_nonneg ‖y.2‖
    linarith))

theorem norm_snd_le_exRoot (y : Phase) : ‖y.2‖ ≤ exRoot y :=
  le_trans (le_abs_self _) (Real.abs_le_sqrt (by
    have := sq_nonneg ‖y.1‖
    linarith))

theorem contDiff_exRoot : ContDiff ℝ 2 exRoot := by
  unfold exRoot
  refine ContDiff.sqrt ?_ fun y => by positivity
  exact (contDiff_const.add ((contDiff_norm_sq ℝ).comp contDiff_fst)).add
    ((contDiff_norm_sq ℝ).comp contDiff_snd)

theorem fderiv_exRoot_apply (y v : Phase) :
    fderiv ℝ exRoot y v = (inner ℝ y.1 v.1 + inner ℝ y.2 v.2) / exRoot y := by
  have h1 := (hasStrictFDerivAt_norm_sq y.1).hasFDerivAt.comp y
    (ContinuousLinearMap.hasFDerivAt (ContinuousLinearMap.fst ℝ CoulombCutoff.Pos CoulombCutoff.Pos))
  have h2 := (hasStrictFDerivAt_norm_sq y.2).hasFDerivAt.comp y
    (ContinuousLinearMap.hasFDerivAt (ContinuousLinearMap.snd ℝ CoulombCutoff.Pos CoulombCutoff.Pos))
  have hpos : (1 + ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2 : ℝ) ≠ 0 := by positivity
  have h := ((h1.const_add 1).add h2).sqrt hpos
  have hd : fderiv ℝ exRoot y = _ := (h : HasFDerivAt exRoot _ y).fderiv
  rw [hd]
  have hs : Real.sqrt (1 + ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  simp [nsmul_eq_mul]
  unfold exRoot
  field_simp

theorem abs_inner_fst_le (y v : Phase) :
    |inner ℝ y.1 v.1| ≤ exRoot y * ‖v‖ :=
  (abs_real_inner_le_norm _ _).trans (mul_le_mul (norm_fst_le_exRoot y)
    (norm_fst_le v) (norm_nonneg _) (exRoot_pos y).le)

theorem abs_inner_snd_le (y v : Phase) :
    |inner ℝ y.2 v.2| ≤ exRoot y * ‖v‖ :=
  (abs_real_inner_le_norm _ _).trans (mul_le_mul (norm_snd_le_exRoot y)
    (norm_snd_le v) (norm_nonneg _) (exRoot_pos y).le)

/-- First derivative: `‖∇ exRoot‖ ≤ 2`. -/
theorem norm_fderiv_exRoot_le (y : Phase) : ‖fderiv ℝ exRoot y‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
  rw [fderiv_exRoot_apply, Real.norm_eq_abs, abs_div, abs_of_pos (exRoot_pos y),
    div_le_iff₀ (exRoot_pos y)]
  have h1 := abs_add_le (inner ℝ y.1 v.1) (inner ℝ y.2 v.2)
  have h2 := abs_inner_fst_le y v
  have h3 := abs_inner_snd_le y v
  nlinarith [norm_nonneg v, exRoot_pos y]

theorem contDiff_fderiv_exRoot : ContDiff ℝ 1 (fderiv ℝ exRoot) :=
  contDiff_exRoot.fderiv_right (m := 1) (by norm_num)

/-- Derivative along a line of the directional derivative `fderiv exRoot · v`. -/
theorem hasDerivAt_fderiv_exRoot_line (z u v : Phase) :
    HasDerivAt (fun t : ℝ => fderiv ℝ exRoot (z + t • u) v)
      (fderiv ℝ (fderiv ℝ exRoot) z u v) 0 := by
  have hD : HasFDerivAt (fderiv ℝ exRoot) (fderiv ℝ (fderiv ℝ exRoot) z) z :=
    (contDiff_fderiv_exRoot.differentiable (by norm_num) z).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => z + t • u) u 0 := by
    have := ((hasDerivAt_id (0:ℝ)).smul_const u).const_add z
    simpa using this
  have hc : HasDerivAt (fun t : ℝ => fderiv ℝ exRoot (z + t • u))
      (fderiv ℝ (fderiv ℝ exRoot) z u) 0 :=
    hD.comp_hasDerivAt_of_eq 0 hline (by simp)
  have := hc.clm_apply (hasDerivAt_const (0:ℝ) v)
  simpa using this

theorem abs_inner_fst_le' (y v : Phase) :
    |inner ℝ y.1 v.1| ≤ ‖y.1‖ * ‖v‖ :=
  (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (norm_fst_le v) (norm_nonneg _))

theorem abs_inner_snd_le' (y v : Phase) :
    |inner ℝ y.2 v.2| ≤ ‖y.2‖ * ‖v‖ :=
  (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (norm_snd_le v) (norm_nonneg _))

/-- Pure algebra of the second derivative along a line. -/
theorem alg_bound (s a b P0 P1 R K : ℝ) (hs : 1 ≤ s)
    (hsq : a ^ 2 + b ^ 2 + 1 = s ^ 2) (hK : 0 ≤ K) (hP1 : |P1| ≤ 2 * K)
    (hPR : |P0| * |R| ≤ (a + b) ^ 2 * K) :
    |(P1 * s - P0 * (R / s)) / s ^ 2| ≤ 3 * K := by
  have hs0 : 0 < s := by linarith
  have hab : (a + b) ^ 2 ≤ 2 * (s ^ 2 - 1) := by nlinarith [sq_nonneg (a - b)]
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < s ^ 2), div_le_iff₀ (by positivity)]
  have hterm : |P0 * (R / s)| = |P0| * |R| / s := by
    rw [abs_mul, abs_div, abs_of_pos hs0]; ring
  have h1 : |P1 * s - P0 * (R / s)| ≤ |P1| * s + |P0| * |R| / s := by
    calc |P1 * s - P0 * (R / s)| ≤ |P1 * s| + |P0 * (R / s)| := abs_sub _ _
      _ = |P1| * s + |P0| * |R| / s := by rw [abs_mul, abs_of_pos hs0, hterm]
  have h2 : |P1| * s + |P0| * |R| / s ≤ 2 * K * s + (a + b) ^ 2 * K / s := by
    have e1 : |P1| * s ≤ 2 * K * s := mul_le_mul_of_nonneg_right hP1 hs0.le
    have e2 : |P0| * |R| / s ≤ (a + b) ^ 2 * K / s := div_le_div_of_nonneg_right hPR hs0.le
    linarith
  have hq : 0 ≤ 3 * s ^ 3 - 2 * s ^ 2 - (a + b) ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg (s - 1)) (by linarith : (0:ℝ) ≤ 3 * s + 2)]
  have h3 : 2 * K * s + (a + b) ^ 2 * K / s ≤ 3 * K * s ^ 2 := by
    have e : 3 * K * s ^ 2 - (2 * K * s + (a + b) ^ 2 * K / s)
        = K / s * (3 * s ^ 3 - 2 * s ^ 2 - (a + b) ^ 2) := by
      field_simp
      ring
    have : 0 ≤ K / s * (3 * s ^ 3 - 2 * s ^ 2 - (a + b) ^ 2) :=
      mul_nonneg (div_nonneg hK hs0.le) hq
    linarith
  linarith

/-- The directional derivative of `fderiv exRoot · v` along `u` at `z`, explicitly. -/
theorem hasDerivAt_fderiv_exRoot_value (z u v : Phase) :
    HasDerivAt (fun t : ℝ => fderiv ℝ exRoot (z + t • u) v)
      ((((inner ℝ u.1 v.1 + inner ℝ u.2 v.2) * exRoot z) -
        (inner ℝ z.1 v.1 + inner ℝ z.2 v.2) * ((inner ℝ z.1 u.1 + inner ℝ z.2 u.2) / exRoot z))
        / exRoot z ^ 2) 0 := by
  have hDe : HasFDerivAt exRoot (fderiv ℝ exRoot z) z :=
    (contDiff_exRoot.differentiable (by norm_num) z).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => z + t • u) u 0 := by
    have := ((hasDerivAt_id (0:ℝ)).smul_const u).const_add z
    simpa using this
  have hq0 : HasDerivAt (fun t : ℝ => exRoot (z + t • u))
      (fderiv ℝ exRoot z u) 0 :=
    hDe.comp_hasDerivAt_of_eq 0 hline (by simp)
  rw [fderiv_exRoot_apply] at hq0
  have hp : HasDerivAt (fun t : ℝ => inner ℝ (z + t • u).1 v.1 + inner ℝ (z + t • u).2 v.2)
      (inner ℝ u.1 v.1 + inner ℝ u.2 v.2) 0 := by
    have hfun : (fun t : ℝ => inner ℝ (z + t • u).1 v.1 + inner ℝ (z + t • u).2 v.2)
        = fun t : ℝ => (inner ℝ z.1 v.1 + inner ℝ z.2 v.2) + t * (inner ℝ u.1 v.1 + inner ℝ u.2 v.2) := by
      funext t
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, inner_add_left,
        real_inner_smul_left]
      ring
    rw [hfun]
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (inner ℝ u.1 v.1 + inner ℝ u.2 v.2)).const_add
      (inner ℝ z.1 v.1 + inner ℝ z.2 v.2)
  have hne : exRoot (z + (0:ℝ) • u) ≠ 0 := by
    simpa using (exRoot_pos z).ne'
  have hdiv := hp.div hq0 hne
  have e : (fun t : ℝ => fderiv ℝ exRoot (z + t • u) v)
      = fun t : ℝ => (inner ℝ (z + t • u).1 v.1 + inner ℝ (z + t • u).2 v.2) / exRoot (z + t • u) := by
    funext t
    exact fderiv_exRoot_apply _ _
  rw [e]
  convert hdiv using 1
  simp only [zero_smul, add_zero]

theorem abs_inner_fst_le_norm (u v : Phase) :
    |inner ℝ u.1 v.1| ≤ ‖u‖ * ‖v‖ :=
  (abs_real_inner_le_norm _ _).trans (mul_le_mul (norm_fst_le u) (norm_fst_le v)
    (norm_nonneg _) (norm_nonneg _))

theorem abs_inner_snd_le_norm (u v : Phase) :
    |inner ℝ u.2 v.2| ≤ ‖u‖ * ‖v‖ :=
  (abs_real_inner_le_norm _ _).trans (mul_le_mul (norm_snd_le u) (norm_snd_le v)
    (norm_nonneg _) (norm_nonneg _))

/-- Second derivative bound (scalar form, for a fixed pair of directions). -/
theorem abs_fderiv_fderiv_exRoot_le (z u v : Phase) :
    |fderiv ℝ (fderiv ℝ exRoot) z u v| ≤ 3 * (‖u‖ * ‖v‖) := by
  rw [(hasDerivAt_fderiv_exRoot_line z u v).unique (hasDerivAt_fderiv_exRoot_value z u v)]
  have hsq : ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 + 1 = exRoot z ^ 2 := by
    unfold exRoot
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hK : 0 ≤ ‖u‖ * ‖v‖ := by positivity
  have hP1 : |inner ℝ u.1 v.1 + inner ℝ u.2 v.2| ≤ 2 * (‖u‖ * ‖v‖) := by
    have := abs_add_le (inner ℝ u.1 v.1) (inner ℝ u.2 v.2)
    linarith [abs_inner_fst_le_norm u v, abs_inner_snd_le_norm u v]
  have hP0 : |inner ℝ z.1 v.1 + inner ℝ z.2 v.2| ≤ (‖z.1‖ + ‖z.2‖) * ‖v‖ := by
    have := abs_add_le (inner ℝ z.1 v.1) (inner ℝ z.2 v.2)
    linarith [abs_inner_fst_le' z v, abs_inner_snd_le' z v]
  have hR : |inner ℝ z.1 u.1 + inner ℝ z.2 u.2| ≤ (‖z.1‖ + ‖z.2‖) * ‖u‖ := by
    have := abs_add_le (inner ℝ z.1 u.1) (inner ℝ z.2 u.2)
    linarith [abs_inner_fst_le' z u, abs_inner_snd_le' z u]
  have hPR : |inner ℝ z.1 v.1 + inner ℝ z.2 v.2| * |inner ℝ z.1 u.1 + inner ℝ z.2 u.2|
      ≤ (‖z.1‖ + ‖z.2‖) ^ 2 * (‖u‖ * ‖v‖) := by
    calc _ ≤ ((‖z.1‖ + ‖z.2‖) * ‖v‖) * ((‖z.1‖ + ‖z.2‖) * ‖u‖) :=
          mul_le_mul hP0 hR (abs_nonneg _) (by positivity)
      _ = _ := by ring
  exact alg_bound (exRoot z) ‖z.1‖ ‖z.2‖ _ _ _ _ (one_le_exRoot z) hsq hK hP1 hPR

theorem norm_iteratedFDeriv_two_exRoot_le (z : Phase) :
    ‖iteratedFDeriv ℝ 2 exRoot z‖ ≤ 3 := by
  have e : ‖iteratedFDeriv ℝ 2 exRoot z‖ = ‖fderiv ℝ (fderiv ℝ exRoot) z‖ := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  rw [e]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (M := 3 * ‖u‖) (by positivity) fun v => ?_
  rw [Real.norm_eq_abs]
  have := abs_fderiv_fderiv_exRoot_le z u v
  linarith [mul_assoc (3:ℝ) ‖u‖ ‖v‖]

theorem norm_fderiv_exRoot_le' (z : Phase) : ‖fderiv ℝ exRoot z‖ ≤ 3 :=
  (norm_fderiv_exRoot_le z).trans (by norm_num)

theorem exampleShape_pos (y : Phase) : 0 < exampleShape y :=
  Real.exp_pos _

/-- Dominating function: `e^{-|x|/4} e^{-|v|/4}`. -/
theorem integrable_dom :
    Integrable (fun z : Phase => Real.exp (-(1/4 * ‖z.1‖)) * Real.exp (-(1/4 * ‖z.2‖))) := by
  have hI : Integrable (fun z : Phase => Real.exp (-(1/4 * ‖z.1‖)) * Real.exp (-(1/4 * ‖z.2‖)))
      ((volume : Measure CoulombCutoff.Pos).prod volume) :=
    (CoulombCutoff.integrable_exp_neg_const_mul_norm (c := 1/4) (by norm_num)).mul_prod
      (CoulombCutoff.integrable_exp_neg_const_mul_norm (c := 1/4) (by norm_num))
  exact hI

theorem exampleShape_le_dom (z : Phase) :
    exampleShape z ≤ Real.exp (-(1/4 * ‖z.1‖)) * Real.exp (-(1/4 * ‖z.2‖)) := by
  rw [exampleShape_eq_exp, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have := norm_fst_le_exRoot z
  have := norm_snd_le_exRoot z
  have := exRoot_pos z
  linarith

theorem exp_snd_mul_shape_le_dom (z : Phase) :
    Real.exp (1/2 * ‖z.2‖) * exampleShape z ≤
      Real.exp (-(1/4 * ‖z.1‖)) * Real.exp (-(1/4 * ‖z.2‖)) := by
  rw [exampleShape_eq_exp, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have := norm_fst_le_exRoot z
  have := norm_snd_le_exRoot z
  linarith

theorem integrable_exampleShape : Integrable exampleShape := by
  refine integrable_dom.mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
  · exact (contDiff_exRoot.neg.exp.continuous).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (exampleShape_pos z).le]
    exact exampleShape_le_dom z

theorem exI_pos : 0 < ∫ y, exampleShape y :=
  integral_exp_pos (f := fun y => -exRoot y) integrable_exampleShape

theorem exampleDensity_pos (z : Phase) : 0 < exampleDensity z :=
  div_pos (exampleShape_pos z) exI_pos

theorem integrable_exampleDensity : Integrable exampleDensity :=
  integrable_exampleShape.div_const _

theorem integral_exampleDensity : ∫ z, exampleDensity z = 1 := by
  show ∫ z, exampleShape z / (∫ y, exampleShape y) = 1
  rw [integral_div]
  exact div_self exI_pos.ne'

theorem contDiff_exampleDensity : ContDiff ℝ 2 exampleDensity :=
  (contDiff_exRoot.neg.exp).div_const _

theorem integrable_exp_mul_exampleDensity :
    Integrable (fun z : Phase => Real.exp (1/2 * ‖z.2‖) * exampleDensity z) := by
  refine (integrable_dom.const_mul (1 / ∫ y, exampleShape y)).mono' ?_
    (Filter.Eventually.of_forall fun z => ?_)
  · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_snd.norm)).mul
      (((Real.continuous_exp.comp contDiff_exRoot.continuous.neg)).div_const _)).aestronglyMeasurable
  · have hnn : 0 ≤ Real.exp (1/2 * ‖z.2‖) * exampleDensity z :=
      mul_nonneg (Real.exp_pos _).le (exampleDensity_pos z).le
    rw [Real.norm_of_nonneg hnn]
    have key : Real.exp (1/2 * ‖z.2‖) * exampleDensity z
        = (Real.exp (1/2 * ‖z.2‖) * exampleShape z) / (∫ y, exampleShape y) := by
      unfold exampleDensity; ring
    calc Real.exp (1/2 * ‖z.2‖) * exampleDensity z
        = (Real.exp (1/2 * ‖z.2‖) * exampleShape z) / (∫ y, exampleShape y) := key
      _ ≤ (Real.exp (-(1/4 * ‖z.1‖)) * Real.exp (-(1/4 * ‖z.2‖))) / (∫ y, exampleShape y) :=
          div_le_div_of_nonneg_right (exp_snd_mul_shape_le_dom z) exI_pos.le
      _ = 1 / (∫ y, exampleShape y) * (Real.exp (-(1/4 * ‖z.1‖)) * Real.exp (-(1/4 * ‖z.2‖))) := by
          ring

theorem log_exampleDensity (z : Phase) :
    Real.log (exampleDensity z) = -exRoot z + -Real.log (∫ y, exampleShape y) := by
  unfold exampleDensity
  rw [Real.log_div (exampleShape_pos z).ne' exI_pos.ne', exampleShape_eq_exp, Real.log_exp]
  ring

theorem example_isShortDatum : ∃ M : ℝ, CoulombCutoff.IsShortDatum (1/2) M 3 exampleDensity := by
  refine ⟨∫ z, Real.exp (1/2 * ‖z.2‖) * exampleDensity z, ?_⟩
  have hlogfun : (fun z => Real.log (exampleDensity z))
      = fun z => (-exRoot) z + -Real.log (∫ y, exampleShape y) := by
    funext z
    rw [log_exampleDensity]
    rfl
  refine ⟨by norm_num, fun z => exampleDensity_pos z, contDiff_exampleDensity,
    integrable_exampleDensity, integral_exampleDensity, integrable_exp_mul_exampleDensity,
    le_rfl, ?_, ?_⟩
  · intro z
    rw [← norm_iteratedFDeriv_one, hlogfun, iteratedFDeriv_add_const (by norm_num),
      iteratedFDeriv_neg, Pi.neg_apply, norm_neg, norm_iteratedFDeriv_one]
    exact norm_fderiv_exRoot_le' z
  · intro z
    rw [hlogfun, iteratedFDeriv_add_const (by norm_num), iteratedFDeriv_neg, Pi.neg_apply,
      norm_neg]
    exact norm_iteratedFDeriv_two_exRoot_le z

end RepulsiveChaos.FinalProofs
