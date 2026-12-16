module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import CoulombCutoff.Setting.PhaseSpace

/-!
# Bernstein's inequality for bounded nonnegative variables

Realises the Bernstein inequality used in rev4 §3.1 (R4.3.1, node A.I6.1): "a sum of independent
non-negative variables bounded by `b`, with total mean `u`, is `O_A(u + p b)` with parameter `A`".
Lean form: for independent `[0, b]`-valued `X i` with total mean `u`, the sum exceeds
`2 (u + t b)` with probability at most `e^{-t}` (from `E e^{X/b} ≤ exp((e-1) E X / b)` and
Chernoff, `e - 1 < 2`). The paper's parameter-`A` form is the corollary with `t = A p`.
Differs from the paper: the implicit constant is the explicit `2`.

Signed form (REVIEW_FINDINGS F9): `bernstein_signed` is the variance form of Bernstein for centred
independent real variables with `|X_i| ≤ b` (rev4 eq:force outer part, where the summands
`N⁻¹ K_ε(x_i - x_k) 1_{|·|>b} - (N-1)⁻¹ E_t(x_i)` are centred and bounded but signed), with
`P(|∑ X_i| ≥ √(2σ² t) + (2/3) b t) ≤ 2 e^{-t}` (the classical constant is `b t/3` and one-sided;
this weaker two-sided form is stated). `bernstein_signed_vector` is the vector form for
`Pos`-valued variables via coordinates, losing a factor `√3` and a union bound over 3 coordinates.

Proof: Chernoff method; the per-variable mgf bounds are `e^y ≤ 1 + y + y²/(2(1 - B/3))` (series
comparison) and, for the nonnegative form, convexity of `exp`. The signed form uses
`λ = s / (σ² + 2cs)`, `c = b/3`, which gives `P(S ≥ √(2σ²t) + 2ct) ≤ e^{-t}`.

Main declarations: `bernstein_sum_le`, `bernstein_sum_le_param`, `bernstein_signed`,
`bernstein_signed_vector`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory ProbabilityTheory

/-- `2 * 3^k ≤ (k+2)!`, for the geometric comparison of the exponential series. -/
lemma bernstein_two_mul_pow_three_le_factorial (k : ℕ) : 2 * 3 ^ k ≤ (k + 2).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by ring, Nat.factorial_succ, pow_succ]
    nlinarith

/-- `e^y ≤ 1 + y + y² / (2 (1 - y/3))` for `0 ≤ y < 3` (series comparison with a geometric series). -/
lemma bernstein_exp_le_geom (y : ℝ) (h0 : 0 ≤ y) (h3 : y < 3) :
    Real.exp y ≤ 1 + y + y ^ 2 / (2 * (1 - y / 3)) := by
  have hs := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) y
  rw [← Real.exp_eq_exp_ℝ] at hs
  have hs2 := (hasSum_nat_add_iff' 2).mpr hs
  have hgeo : HasSum (fun k : ℕ => y ^ 2 / 2 * (y / 3) ^ k) (y ^ 2 / 2 * (1 - y / 3)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) (by linarith)).mul_left _
  have hle : Real.exp y - ∑ i ∈ Finset.range 2, y ^ i / (i.factorial : ℝ) ≤ y ^ 2 / 2 * (1 - y / 3)⁻¹ := by
    refine hasSum_le (fun k => ?_) hs2 hgeo
    have hf := bernstein_two_mul_pow_three_le_factorial k
    have hf' : (2 : ℝ) * 3 ^ k ≤ ((k + 2).factorial : ℝ) := by exact_mod_cast hf
    rw [div_le_iff₀ (by positivity)]
    calc y ^ (k + 2) = y ^ 2 / 2 * (y / 3) ^ k * (2 * 3 ^ k) := by
          rw [div_pow, pow_add]; field_simp
      _ ≤ _ := by gcongr
  have : ∑ i ∈ Finset.range 2, y ^ i / (i.factorial : ℝ) = 1 + y := by
    simp [Finset.sum_range_succ]
  rw [this] at hle
  have h1 : 0 < 1 - y / 3 := by linarith
  have : y ^ 2 / (2 * (1 - y / 3)) = y ^ 2 / 2 * (1 - y / 3)⁻¹ := by field_simp
  linarith

/-- `e^y ≤ 1 + y + y²/2` for `y ≤ 0`. -/
lemma bernstein_exp_le_neg (y : ℝ) (h : y ≤ 0) : Real.exp y ≤ 1 + y + y ^ 2 / 2 := by
  have hanti : Antitone (fun x : ℝ => 1 + x + x ^ 2 / 2 - Real.exp x) := by
    apply antitone_of_deriv_nonpos
    · fun_prop
    · intro x
      have : HasDerivAt (fun x : ℝ => 1 + x + x ^ 2 / 2 - Real.exp x) (0 + 1 + x - Real.exp x) x := by
        have := (((hasDerivAt_id x).const_add 1).add ((hasDerivAt_pow 2 x).div_const 2)).sub (Real.hasDerivAt_exp x)
        convert this using 1
        · ext z; simp
        · simp
      rw [this.deriv]
      linarith [Real.add_one_le_exp x]
  have := hanti h
  simp at this
  linarith

/-- `e^y ≤ 1 + y + y² / (2 (1 - B/3))` for `y ≤ B`, `0 ≤ B < 3` (the Bernstein exponential inequality). -/
lemma bernstein_exp_le_of_le (y B : ℝ) (hB0 : 0 ≤ B) (hB3 : B < 3) (hy : y ≤ B) :
    Real.exp y ≤ 1 + y + y ^ 2 / (2 * (1 - B / 3)) := by
  have h1 : 0 < 1 - B / 3 := by linarith
  rcases le_total y 0 with h | h
  · have := bernstein_exp_le_neg y h
    have : y ^ 2 / 2 ≤ y ^ 2 / (2 * (1 - B / 3)) := by
      apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      nlinarith
    linarith
  · have := bernstein_exp_le_geom y h (by linarith)
    have : y ^ 2 / (2 * (1 - y / 3)) ≤ y ^ 2 / (2 * (1 - B / 3)) := by
      apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      nlinarith
    linarith


/-- Moment generating function bound for a centred variable with `|X| ≤ b`: for `0 ≤ l`, `l b < 3`,
`E e^{l X} ≤ exp (l² / (2 (1 - l b/3)) · E X²)`. -/
lemma bernstein_mgf_le_of_centred {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (b : ℝ) (hb : 0 ≤ b) (hmeas : Measurable X) (hcent : ∫ ω, X ω ∂P = 0)
    (hbound : ∀ᵐ ω ∂P, |X ω| ≤ b) (l : ℝ) (hl0 : 0 ≤ l) (hl3 : l * b < 3) :
    mgf X P l ≤ Real.exp (l ^ 2 / (2 * (1 - l * b / 3)) * ∫ ω, X ω ^ 2 ∂P) := by
  have hXint : Integrable X P :=
    Integrable.of_bound hmeas.aestronglyMeasurable b
      (by filter_upwards [hbound] with ω h; simpa using h)
  have hX2int : Integrable (fun ω => X ω ^ 2) P :=
    Integrable.of_bound (hmeas.pow_const 2).aestronglyMeasurable (b ^ 2)
      (by
        filter_upwards [hbound] with ω h
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) h 2)
  have hexpint : Integrable (fun ω => Real.exp (l * X ω)) P :=
    Integrable.of_bound (by fun_prop : Measurable fun ω => Real.exp (l * X ω)).aestronglyMeasurable
      (Real.exp (l * b))
      (by
        filter_upwards [hbound] with ω h
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) h) hl0)
  set K := l ^ 2 / (2 * (1 - l * b / 3)) with hK
  have hfint : Integrable (fun ω => 1 + l * X ω + K * X ω ^ 2) P :=
    ((integrable_const 1).add (hXint.const_mul l)).add (hX2int.const_mul K)
  have hmono : ∫ ω, Real.exp (l * X ω) ∂P ≤ ∫ ω, (1 + l * X ω + K * X ω ^ 2) ∂P := by
    apply integral_mono_ae hexpint hfint
    filter_upwards [hbound] with ω h
    have hy : l * X ω ≤ l * b := mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) h) hl0
    have := bernstein_exp_le_of_le (l * X ω) (l * b) (by positivity) hl3 hy
    calc Real.exp (l * X ω) ≤ 1 + l * X ω + (l * X ω) ^ 2 / (2 * (1 - l * b / 3)) := this
      _ = 1 + l * X ω + K * X ω ^ 2 := by rw [hK]; ring
  have hval : ∫ ω, (1 + l * X ω + K * X ω ^ 2) ∂P = 1 + K * ∫ ω, X ω ^ 2 ∂P := by
    have h1 : Integrable (fun ω => 1 + l * X ω) P := (integrable_const 1).add (hXint.const_mul l)
    rw [integral_add h1 (hX2int.const_mul K)]
    rw [integral_add (integrable_const (1:ℝ)) (hXint.const_mul l), integral_const_mul,
      integral_const_mul, hcent]
    simp
  calc mgf X P l = ∫ ω, Real.exp (l * X ω) ∂P := rfl
    _ ≤ 1 + K * ∫ ω, X ω ^ 2 ∂P := hval ▸ hmono
    _ ≤ _ := by linarith [Real.add_one_le_exp (K * ∫ ω, X ω ^ 2 ∂P)]

/-- Chernoff bound for a sum of independent variables bounded by `b` in absolute value, given
per-variable mgf bounds `mgf (X i) l ≤ exp (a i)`: `P(s ≤ ∑ X i) ≤ exp (-l s + ∑ a i)`. -/
lemma bernstein_chernoff_sum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (X : Fin n → Ω → ℝ) (b : ℝ) (hmeas : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hbound : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ b) (l : ℝ) (hl : 0 ≤ l)
    (a : Fin n → ℝ) (hmgf : ∀ i, mgf (X i) P l ≤ Real.exp (a i)) (s : ℝ) :
    P {ω | s ≤ ∑ i, X i ω} ≤ ENNReal.ofReal (Real.exp (-l * s + ∑ i, a i)) := by
  have hSmeas : Measurable (fun ω => ∑ i, X i ω) := Finset.measurable_sum _ (fun i _ => hmeas i)
  have hall : ∀ᵐ ω ∂P, ∀ i, |X i ω| ≤ b := ae_all_iff.mpr hbound
  have hint : Integrable (fun ω => Real.exp (l * ∑ i, X i ω)) P :=
    Integrable.of_bound (by fun_prop : Measurable fun ω => Real.exp (l * ∑ i, X i ω)).aestronglyMeasurable
      (Real.exp (l * (n * b)))
      (by
        filter_upwards [hall] with ω h
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_left _ hl
        calc ∑ i, X i ω ≤ ∑ _i : Fin n, b := Finset.sum_le_sum (fun i _ => le_trans (le_abs_self _) (h i))
          _ = n * b := by simp)
  have hM := measure_ge_le_exp_mul_mgf (μ := P) (X := fun ω => ∑ i, X i ω) s hl hint
  have hmgfsum : mgf (fun ω => ∑ i, X i ω) P l = ∏ i, mgf (X i) P l := by
    have := hindep.mgf_sum (t := l) hmeas Finset.univ
    simpa [Finset.sum_fn] using this
  have hprod : ∏ i, mgf (X i) P l ≤ Real.exp (∑ i, a i) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => hmgf i)
    exact integral_nonneg (fun _ => (Real.exp_pos _).le)
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  calc P.real {ω | s ≤ ∑ i, X i ω} ≤ Real.exp (-l * s) * mgf (fun ω => ∑ i, X i ω) P l := hM
    _ ≤ Real.exp (-l * s) * Real.exp (∑ i, a i) := by
        rw [hmgfsum]; gcongr
    _ = _ := by rw [Real.exp_add]

/-- `e^z ≤ 1 + (e - 1) z` for `z ∈ [0, 1]` (convexity of `exp`). -/
lemma bernstein_exp_le_one_add_sub_one_mul (z : ℝ) (h0 : 0 ≤ z) (h1 : z ≤ 1) :
    Real.exp z ≤ 1 + (Real.exp 1 - 1) * z := by
  have := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (1:ℝ)) (show (0:ℝ) ≤ 1 - z by linarith)
    h0 (show (1 - z) + z = 1 by ring)
  simp at this
  linarith

/-- `E e^{X/b} ≤ exp ((e-1) E X / b)` for `X ∈ [0, b]` a.s. -/
lemma bernstein_mgf_le_of_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (b : ℝ) (hb : 0 < b) (hmeas : Measurable X)
    (hbound : ∀ᵐ ω ∂P, X ω ∈ Set.Icc (0 : ℝ) b) :
    mgf X P (1 / b) ≤ Real.exp ((Real.exp 1 - 1) / b * ∫ ω, X ω ∂P) := by
  have hXint : Integrable X P :=
    Integrable.of_bound hmeas.aestronglyMeasurable b
      (by filter_upwards [hbound] with ω h
          rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2)
  have hexpint : Integrable (fun ω => Real.exp (1 / b * X ω)) P :=
    Integrable.of_bound (by fun_prop : Measurable fun ω => Real.exp (1 / b * X ω)).aestronglyMeasurable
      (Real.exp 1)
      (by
        filter_upwards [hbound] with ω h
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
        apply Real.exp_le_exp.mpr
        rw [one_div, inv_mul_le_iff₀ hb]; simpa using h.2)
  have hfint : Integrable (fun ω => 1 + (Real.exp 1 - 1) / b * X ω) P :=
    (integrable_const 1).add (hXint.const_mul _)
  have hmono : ∫ ω, Real.exp (1 / b * X ω) ∂P ≤ ∫ ω, (1 + (Real.exp 1 - 1) / b * X ω) ∂P := by
    apply integral_mono_ae hexpint hfint
    filter_upwards [hbound] with ω h
    have := bernstein_exp_le_one_add_sub_one_mul (1 / b * X ω) (by have := h.1; positivity)
      (by rw [one_div, inv_mul_le_iff₀ hb]; simpa using h.2)
    calc Real.exp (1 / b * X ω) ≤ _ := this
      _ = _ := by ring
  have hval : ∫ ω, (1 + (Real.exp 1 - 1) / b * X ω) ∂P = 1 + (Real.exp 1 - 1) / b * ∫ ω, X ω ∂P := by
    rw [integral_add (integrable_const (1:ℝ)) (hXint.const_mul _), integral_const_mul]
    simp
  calc mgf X P (1 / b) = ∫ ω, Real.exp (1 / b * X ω) ∂P := rfl
    _ ≤ 1 + (Real.exp 1 - 1) / b * ∫ ω, X ω ∂P := hval ▸ hmono
    _ ≤ _ := by linarith [Real.add_one_le_exp ((Real.exp 1 - 1) / b * ∫ ω, X ω ∂P)]

/-- Bernstein for independent `[0, b]`-valued variables (R4.3.1, A.I6.1):
`P(∑ Xᵢ ≥ 2 (∑ E Xᵢ + t b)) ≤ e^{-t}` for every `t ≥ 0`. -/
theorem bernstein_sum_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (X : Fin n → Ω → ℝ) (b : ℝ) (hb : 0 < b)
    (hmeas : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hbound : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) b) (t : ℝ) (ht : 0 ≤ t) :
    P {ω | 2 * (∑ i, ∫ ω', X i ω' ∂P + t * b) ≤ ∑ i, X i ω} ≤ ENNReal.ofReal (Real.exp (-t)) := by
  have habs : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ b := fun i => by
    filter_upwards [hbound i] with ω h
    rw [abs_of_nonneg h.1]; exact h.2
  have h1 := bernstein_chernoff_sum P X b hmeas hindep habs (1 / b) (by positivity)
    (fun i => (Real.exp 1 - 1) / b * ∫ ω, X i ω ∂P)
    (fun i => bernstein_mgf_le_of_nonneg P (X i) b hb (hmeas i) (hbound i))
    (2 * (∑ i, ∫ ω', X i ω' ∂P + t * b))
  refine h1.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  have hu : 0 ≤ ∑ i, ∫ ω', X i ω' ∂P :=
    Finset.sum_nonneg (fun i _ => integral_nonneg_of_ae (by
      filter_upwards [hbound i] with ω h using h.1))
  have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  rw [← Finset.mul_sum]
  set u := ∑ i, ∫ ω', X i ω' ∂P
  have : -(1 / b) * (2 * (u + t * b)) + (Real.exp 1 - 1) / b * u = -2 * t + (Real.exp 1 - 3) / b * u := by
    field_simp; ring
  rw [this]
  have : (Real.exp 1 - 3) / b * u ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le) hu
  linarith

/-- Parameter form of Bernstein (R4.3.1, A.I6.1): with `t = A p`, the sum is at most
`2 (u + A p b)` outside an event of probability `≤ e^{-A p}` ("`O_A(u + p b)` with parameter `A`"). -/
theorem bernstein_sum_le_param {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (X : Fin n → Ω → ℝ) (b : ℝ) (hb : 0 < b)
    (hmeas : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hbound : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) b) (A p : ℝ) (hA : 0 ≤ A) (hp : 0 ≤ p) :
    P {ω | 2 * (∑ i, ∫ ω', X i ω' ∂P + A * p * b) ≤ ∑ i, X i ω} ≤
      ENNReal.ofReal (Real.exp (-(A * p))) :=
  bernstein_sum_le P X b hb hmeas hindep hbound (A * p) (mul_nonneg hA hp)

/-- One-sided variance Bernstein: `P(√(2σ²t) + (2/3) b t ≤ ∑ X i) ≤ e^{-t}` for `t > 0`, centred
independent `X i` with `|X i| ≤ b`, `∑ E (X i)² ≤ σ²`. Chernoff with `l = s / (σ² + 2 c s)`, `c = b/3`. -/
lemma bernstein_one_sided {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (X : Fin n → Ω → ℝ) (b σsq : ℝ) (hb : 0 < b) (hσ : 0 ≤ σsq)
    (hmeas : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hcentred : ∀ i, ∫ ω', X i ω' ∂P = 0)
    (hbound : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ b)
    (hvar : ∑ i, ∫ ω', (X i ω') ^ 2 ∂P ≤ σsq) (t : ℝ) (ht : 0 < t) :
    P {ω | Real.sqrt (2 * σsq * t) + 2 / 3 * b * t ≤ ∑ i, X i ω} ≤
      ENNReal.ofReal (Real.exp (-t)) := by
  set c := b / 3 with hc
  have hc0 : 0 < c := by positivity
  set r := Real.sqrt (2 * σsq * t) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = 2 * σsq * t := Real.sq_sqrt (by positivity)
  set s := r + 2 * c * t with hs
  have hs0 : 0 < s := by positivity
  have hD : 0 < σsq + c * s := by positivity
  have hE : 0 < σsq + 2 * c * s := by positivity
  set l := s / (σsq + 2 * c * s) with hl
  have hl0 : 0 ≤ l := by positivity
  have hlc : l * c = c * s / (σsq + 2 * c * s) := by rw [hl]; ring
  have hlc1 : l * c < 1 := by
    rw [hlc, div_lt_one hE]; nlinarith
  have hlb : l * b < 3 := by
    have : l * b = 3 * (l * c) := by rw [hc]; ring
    linarith
  have h1 : 0 < 1 - l * b / 3 := by
    have : l * b / 3 = l * c := by rw [hc]; ring
    linarith
  have hchern := bernstein_chernoff_sum P X b hmeas hindep hbound l hl0
    (fun i => l ^ 2 / (2 * (1 - l * b / 3)) * ∫ ω, X i ω ^ 2 ∂P)
    (fun i => bernstein_mgf_le_of_centred P (X i) b hb.le (hmeas i) (hcentred i) (hbound i) l hl0 hlb) s
  have hset : {ω | Real.sqrt (2 * σsq * t) + 2 / 3 * b * t ≤ ∑ i, X i ω} =
      {ω | s ≤ ∑ i, X i ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, hs, hr, hc]; constructor <;> intro h <;> linarith
  rw [hset]
  refine hchern.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  rw [← Finset.mul_sum]
  set K := l ^ 2 / (2 * (1 - l * b / 3)) with hK
  have hK0 : 0 ≤ K := by positivity
  have hKv : K * ∑ i, ∫ ω, X i ω ^ 2 ∂P ≤ K * σsq := mul_le_mul_of_nonneg_left hvar hK0
  have hkey : -l * s + K * σsq = -(s ^ 2 / (2 * (σsq + c * s))) := by
    have : l * b / 3 = l * c := by rw [hc]; ring
    have h1c : 1 - l * c = (σsq + c * s) / (σsq + 2 * c * s) := by
      rw [hlc]; field_simp; ring
    rw [hK, this, h1c, hl]
    have hD' := hD.ne'
    have hE' := hE.ne'
    field_simp
    ring
  have hfin : t ≤ s ^ 2 / (2 * (σsq + c * s)) := by
    rw [le_div_iff₀ (by positivity)]
    have : 0 ≤ c * r * t := by positivity
    nlinarith
  linarith

/-- **Bernstein, signed form** (REVIEW_FINDINGS F9; used by `force_outer_part_le`): for independent
real variables `X i`, centred, `|X i| ≤ b` a.s., with `∑ ∫ (X i)² ≤ σ²`,
`P(√(2σ² t) + (2/3) b t ≤ |∑ X i|) ≤ 2 e^{-t}` for every `t ≥ 0`. -/
theorem bernstein_signed {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (X : Fin n → Ω → ℝ) (b σsq : ℝ) (hb : 0 < b) (hσ : 0 ≤ σsq)
    (hmeas : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hcentred : ∀ i, ∫ ω', X i ω' ∂P = 0)
    (hbound : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ b)
    (hvar : ∑ i, ∫ ω', (X i ω') ^ 2 ∂P ≤ σsq) (t : ℝ) (ht : 0 ≤ t) :
    P {ω | Real.sqrt (2 * σsq * t) + 2 / 3 * b * t ≤ |∑ i, X i ω|} ≤
      ENNReal.ofReal (2 * Real.exp (-t)) := by
  rcases ht.eq_or_lt with h0 | htpos
  · subst h0
    have : (1 : ENNReal) ≤ ENNReal.ofReal (2 * Real.exp (-0)) := by
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      simp
    exact (prob_le_one).trans this
  · have h1 := bernstein_one_sided P X b σsq hb hσ hmeas hindep hcentred hbound hvar t htpos
    have h2 := bernstein_one_sided P (fun i ω => -X i ω) b σsq hb hσ (fun i => (hmeas i).neg)
      (hindep.comp (fun _ => fun x : ℝ => -x) (fun _ => measurable_neg))
      (fun i => by simp [integral_neg, hcentred i])
      (fun i => by filter_upwards [hbound i] with ω h using by simpa using h)
      (by simpa using hvar) t htpos
    have hsub : {ω | Real.sqrt (2 * σsq * t) + 2 / 3 * b * t ≤ |∑ i, X i ω|} ⊆
        {ω | Real.sqrt (2 * σsq * t) + 2 / 3 * b * t ≤ ∑ i, X i ω} ∪
        {ω | Real.sqrt (2 * σsq * t) + 2 / 3 * b * t ≤ ∑ i, -X i ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.sum_neg_distrib] at hω ⊢
      rcases le_abs'.mp hω with h | h
      · right; linarith
      · left; linarith
    calc P _ ≤ P ({ω | Real.sqrt (2 * σsq * t) + 2 / 3 * b * t ≤ ∑ i, X i ω} ∪
        {ω | Real.sqrt (2 * σsq * t) + 2 / 3 * b * t ≤ ∑ i, -X i ω}) := measure_mono hsub
      _ ≤ _ := measure_union_le _ _
      _ ≤ ENNReal.ofReal (Real.exp (-t)) + ENNReal.ofReal (Real.exp (-t)) := add_le_add h1 h2
      _ = _ := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]; ring_nf

/-- **Bernstein, vector form** (REVIEW_FINDINGS F9), from `bernstein_signed` coordinatewise: for
independent `Pos`-valued `Y i` whose coordinates are centred with `|(Y i ω) j| ≤ b` a.s. and
`∑ ∫ ‖Y i‖² ≤ σ²`, `P(√3 (√(2σ² t) + (2/3) b t) ≤ ‖∑ Y i‖) ≤ 6 e^{-t}`. -/
theorem bernstein_signed_vector {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (Y : Fin n → Ω → Pos) (b σsq : ℝ) (hb : 0 < b)
    (hσ : 0 ≤ σsq) (hmeas : ∀ i, Measurable (Y i)) (hindep : iIndepFun Y P)
    (hcentred : ∀ i (j : Fin 3), ∫ ω', (Y i ω') j ∂P = 0)
    (hbound : ∀ i (j : Fin 3), ∀ᵐ ω ∂P, |(Y i ω) j| ≤ b)
    (hvar : ∑ i, ∫ ω', ‖Y i ω'‖ ^ 2 ∂P ≤ σsq) (t : ℝ) (ht : 0 ≤ t) :
    P {ω | Real.sqrt 3 * (Real.sqrt (2 * σsq * t) + 2 / 3 * b * t) ≤ ‖∑ i, Y i ω‖} ≤
      ENNReal.ofReal (6 * Real.exp (-t)) := by
  have hcoord : ∀ j : Fin 3, Measurable (fun x : Pos => x j) := fun j =>
    (EuclideanSpace.proj j).continuous.measurable
  have hnorm2 : ∀ (x : Pos) (j : Fin 3), (x j) ^ 2 ≤ ‖x‖ ^ 2 := by
    intro x j
    rw [EuclideanSpace.norm_sq_eq]
    have := Finset.single_le_sum (f := fun k => ‖x k‖ ^ 2) (fun k _ => by positivity)
      (Finset.mem_univ j)
    simpa only [Real.norm_eq_abs, sq_abs] using this
  have hint : ∀ i, Integrable (fun ω => ‖Y i ω‖ ^ 2) P := by
    intro i
    refine Integrable.of_bound ((hmeas i).norm.pow_const 2).aestronglyMeasurable (3 * b ^ 2) ?_
    have hall : ∀ᵐ ω ∂P, ∀ j, |(Y i ω) j| ≤ b := ae_all_iff.mpr (hbound i)
    filter_upwards [hall] with ω h
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs]
    have := fun j => pow_le_pow_left₀ (abs_nonneg _) (h j) 2
    nlinarith [this 0, this 1, this 2]
  have hper : ∀ j : Fin 3, P {ω | Real.sqrt (2 * σsq * t) + 2 / 3 * b * t ≤ |∑ i, (Y i ω) j|} ≤
      ENNReal.ofReal (2 * Real.exp (-t)) := by
    intro j
    apply bernstein_signed P (fun i ω => (Y i ω) j) b σsq hb hσ
      (fun i => (hcoord j).comp (hmeas i))
      (hindep.comp (fun _ => fun x : Pos => x j) (fun _ => hcoord j))
      (fun i => hcentred i j) (fun i => hbound i j) _ t ht
    refine le_trans (Finset.sum_le_sum (fun i _ => ?_)) hvar
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun ω => by positivity)) (hint i)
    exact Filter.Eventually.of_forall (fun ω => hnorm2 _ j)
  have hsub : {ω | Real.sqrt 3 * (Real.sqrt (2 * σsq * t) + 2 / 3 * b * t) ≤ ‖∑ i, Y i ω‖} ⊆
      ⋃ j : Fin 3, {ω | Real.sqrt (2 * σsq * t) + 2 / 3 * b * t ≤ |∑ i, (Y i ω) j|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
    by_contra hcon
    push Not at hcon
    set r := Real.sqrt (2 * σsq * t) + 2 / 3 * b * t with hr
    have hr0 : 0 ≤ r := by positivity
    have hcoordsum : ∀ j, (∑ i, Y i ω) j = ∑ i, (Y i ω) j := fun j => by simp
    have hlt : ‖∑ i, Y i ω‖ ^ 2 < 3 * r ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, hcoordsum]
      have h0 := hcon 0
      have h1 := hcon 1
      have h2 := hcon 2
      have a0 := abs_nonneg (∑ i, (Y i ω) 0)
      have a1 := abs_nonneg (∑ i, (Y i ω) 1)
      have a2 := abs_nonneg (∑ i, (Y i ω) 2)
      nlinarith
    have h3 : (Real.sqrt 3 * r) ^ 2 = 3 * r ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have := pow_le_pow_left₀ (by positivity) hω 2
    linarith
  calc P _ ≤ P (⋃ j : Fin 3, {ω | Real.sqrt (2 * σsq * t) + 2 / 3 * b * t ≤ |∑ i, (Y i ω) j|}) :=
        measure_mono hsub
    _ ≤ ∑ j : Fin 3, P {ω | Real.sqrt (2 * σsq * t) + 2 / 3 * b * t ≤ |∑ i, (Y i ω) j|} :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _j : Fin 3, ENNReal.ofReal (2 * Real.exp (-t)) := Finset.sum_le_sum (fun j _ => hper j)
    _ = ENNReal.ofReal (6 * Real.exp (-t)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [show ((3 : ℕ) : ENNReal) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by norm_num)]
        ring_nf

end CoulombCutoff
