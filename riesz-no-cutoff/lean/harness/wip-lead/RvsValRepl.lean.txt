module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENat
open Complex (I)

namespace RieszChaos.ProofsB

/-- Derivative bounds for `x ↦ f (t x)` when every derivative of `f` is bounded by `1`. -/
lemma rvsVal_scaled_bound (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hb : ∀ (n : ℕ) (x : ℝ), |iteratedDeriv n f x| ≤ 1) (t : ℝ) :
    ContDiff ℝ 3 (fun x => f (t * x)) ∧
      ∃ K : ℝ, ∀ i : ℕ, i ≤ 3 → ∀ x : ℝ, ‖iteratedFDeriv ℝ i (fun x => f (t * x)) x‖ ≤ K := by
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun x => f (t * x)) := hf.comp (contDiff_const.mul contDiff_id)
  refine ⟨hcd.of_le (by simp), (|t| + 1) ^ 3, fun i hi x => ?_⟩
  have hfi : ContDiff ℝ i f := hf.of_le (by simp)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_comp_const_mul hfi t]
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 : |iteratedDeriv i f (t * x)| ≤ 1 := hb i _
  have h2 : |t| ^ i ≤ (|t| + 1) ^ 3 := by
    calc |t| ^ i ≤ (|t| + 1) ^ i := pow_le_pow_left₀ (abs_nonneg t) (by linarith) i
      _ ≤ (|t| + 1) ^ 3 := pow_le_pow_right₀ (by linarith [abs_nonneg t]) hi
  calc |t| ^ i * |iteratedDeriv i f (t * x)| ≤ |t| ^ i * 1 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = |t| ^ i := mul_one _
    _ ≤ (|t| + 1) ^ 3 := h2

/-- The cosine test function `x ↦ cos (t x)` satisfies the hypotheses of `Repl`. -/
lemma rvsVal_cos_ok (t : ℝ) :
    ContDiff ℝ 3 (fun x => Real.cos (t * x)) ∧
      ∃ K : ℝ, ∀ i : ℕ, i ≤ 3 → ∀ x : ℝ, ‖iteratedFDeriv ℝ i (fun x => Real.cos (t * x)) x‖ ≤ K :=
  rvsVal_scaled_bound Real.cos Real.contDiff_cos
    (fun n x => Real.abs_iteratedDeriv_cos_le_one n x) t

/-- The sine test function `x ↦ sin (t x)` satisfies the hypotheses of `Repl`. -/
lemma rvsVal_sin_ok (t : ℝ) :
    ContDiff ℝ 3 (fun x => Real.sin (t * x)) ∧
      ∃ K : ℝ, ∀ i : ℕ, i ≤ 3 → ∀ x : ℝ, ‖iteratedFDeriv ℝ i (fun x => Real.sin (t * x)) x‖ ≤ K :=
  rvsVal_scaled_bound Real.sin Real.contDiff_sin
    (fun n x => Real.abs_iteratedDeriv_sin_le_one n x) t

/-- Bounded measurable real functions are integrable on a finite measure. -/
lemma rvsVal_integrable_of_abs_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ ω, |f ω| ≤ C) :
    Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hC ω)

/-- Characteristic function of a real pushforward, split into cosine and sine parts. -/
lemma rvsVal_charFun_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : Measurable X) (t : ℝ) :
    charFun (μ.map X) t = ((∫ ω, Real.cos (t * X ω) ∂μ : ℝ) : ℂ)
      + ((∫ ω, Real.sin (t * X ω) ∂μ : ℝ) : ℂ) * I := by
  have hcos : Measurable fun ω => Real.cos (t * X ω) := by fun_prop
  have hsin : Measurable fun ω => Real.sin (t * X ω) := by fun_prop
  have hpt : (fun ω => Complex.exp (↑t * ↑(X ω) * I))
      = fun ω => ((Real.cos (t * X ω) : ℝ) : ℂ) + ((Real.sin (t * X ω) : ℝ) : ℂ) * I := by
    funext ω
    rw [show (↑t * ↑(X ω) * I : ℂ) = ↑(t * X ω) * I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [charFun_apply_real, integral_map hX.aemeasurable (by fun_prop), hpt]
  have hic : Integrable (fun ω => ((Real.cos (t * X ω) : ℝ) : ℂ)) μ :=
    (rvsVal_integrable_of_abs_le μ hcos 1 (fun ω => Real.abs_cos_le_one _)).ofReal
  have his : Integrable (fun ω => ((Real.sin (t * X ω) : ℝ) : ℂ)) μ :=
    (rvsVal_integrable_of_abs_le μ hsin 1 (fun ω => Real.abs_sin_le_one _)).ofReal
  rw [integral_add hic (his.mul_const I), integral_mul_const, integral_complex_ofReal,
    integral_complex_ofReal]

/-- The difference of characteristic functions tends to `0` under `Repl`. -/
lemma rvsVal_charFun_sub {Ω Θ : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
    [∀ j, MeasurableSpace (Θ j)]
    (μ : (j : ℕ) → Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)]
    (ν : (j : ℕ) → Measure (Θ j)) [∀ j, IsProbabilityMeasure (ν j)]
    (X : (j : ℕ) → Ω j → ℝ) (Q : (j : ℕ) → Θ j → ℝ)
    (hX : ∀ j, Measurable (X j)) (hQ : ∀ j, Measurable (Q j))
    (hRepl : ∀ ψ : ℝ → ℝ, ContDiff ℝ 3 ψ →
      (∃ K : ℝ, ∀ i : ℕ, i ≤ 3 → ∀ x : ℝ, ‖iteratedFDeriv ℝ i ψ x‖ ≤ K) →
      Tendsto (fun j => ∫ ω, ψ (X j ω) ∂(μ j) - ∫ y, ψ (Q j y) ∂(ν j)) atTop (𝓝 0))
    (t : ℝ) :
    Tendsto (fun j => charFun ((μ j).map (X j)) t - charFun ((ν j).map (Q j)) t) atTop (𝓝 0) := by
  have hc : Tendsto (fun j => ∫ ω, Real.cos (t * X j ω) ∂(μ j)
      - ∫ y, Real.cos (t * Q j y) ∂(ν j)) atTop (𝓝 0) :=
    hRepl (fun x => Real.cos (t * x)) (rvsVal_cos_ok t).1 (rvsVal_cos_ok t).2
  have hs : Tendsto (fun j => ∫ ω, Real.sin (t * X j ω) ∂(μ j)
      - ∫ y, Real.sin (t * Q j y) ∂(ν j)) atTop (𝓝 0) :=
    hRepl (fun x => Real.sin (t * x)) (rvsVal_sin_ok t).1 (rvsVal_sin_ok t).2
  have key : Tendsto (fun j => (((∫ ω, Real.cos (t * X j ω) ∂(μ j)
      - ∫ y, Real.cos (t * Q j y) ∂(ν j) : ℝ)) : ℂ)
      + ((∫ ω, Real.sin (t * X j ω) ∂(μ j)
      - ∫ y, Real.sin (t * Q j y) ∂(ν j) : ℝ) : ℂ) * I) atTop (𝓝 0) := by
    have h1 := (Complex.continuous_ofReal.tendsto 0).comp hc
    have h2 := (Complex.continuous_ofReal.tendsto 0).comp hs
    simpa using h1.add (h2.mul_const I)
  refine key.congr (fun j => ?_)
  rw [rvsVal_charFun_eq (μ j) (hX j) t, rvsVal_charFun_eq (ν j) (hQ j) t]
  push_cast
  ring

end RieszChaos.ProofsB
