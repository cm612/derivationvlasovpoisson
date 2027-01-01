module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# X2: parametric complex derivatives of exponential integrals

A reusable differentiability lemma for `C ↦ ∫ a, f a * exp (-C * S a)` under a
finite measure, with measurable bounded `S` and integrable `f`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open MeasureTheory Filter Topology Set Classical
open scoped NNReal ENNReal

/-- Complex derivative of a parameter integral with a bounded exponent `S`. -/
lemma trkX2_hasDerivAt_integral_cexp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {S : α → ℝ} {f : α → ℂ} {C0 : ℂ}
    (hS : Measurable S) (hf : Measurable f)
    (hSb : ∃ T : ℝ, 0 ≤ T ∧ ∀ a, |S a| ≤ T) (hfint : Integrable f μ) :
    HasDerivAt (fun C : ℂ => ∫ a, f a * Complex.exp (-C * (S a : ℂ)) ∂μ)
      (∫ a, f a * (Complex.exp (-C0 * (S a : ℂ)) * (-(S a : ℂ))) ∂μ) C0 := by
  obtain ⟨T, hT0, hTb⟩ := hSb
  let F : ℂ → α → ℂ := fun C a => f a * Complex.exp (-C * (S a : ℂ))
  let F' : ℂ → α → ℂ := fun C a =>
    f a * (Complex.exp (-C * (S a : ℂ)) * (-(S a : ℂ)))
  let s : Set ℂ := Metric.ball C0 1
  have hs : s ∈ 𝓝 C0 := Metric.ball_mem_nhds C0 (by norm_num)
  -- measurability of the parameter function
  have hcexp_meas : ∀ C : ℂ, Measurable fun a : α => Complex.exp (-C * (S a : ℂ)) := by
    intro C
    have harg : Measurable fun a : α => -C * (S a : ℂ) :=
      measurable_const.mul (Complex.continuous_ofReal.measurable.comp hS)
    exact Complex.continuous_exp.measurable.comp harg
  have hF_meas : ∀ᶠ C in 𝓝 C0, AEStronglyMeasurable (F C) μ :=
    Filter.Eventually.of_forall fun C => (hf.mul (hcexp_meas C)).aestronglyMeasurable
  -- integrability at the base point
  have hexp_re_le : ∀ (C : ℂ) (a : α),
      (-C * (S a : ℂ)).re ≤ ‖C‖ * T := by
    intro C a
    have hre : (-C * (S a : ℂ)).re = -C.re * S a := by
      rw [Complex.mul_re]
      simp
    rw [hre]
    have h1 : |(-C.re * S a)| ≤ ‖C‖ * T := by
      rw [abs_mul, abs_neg]
      have hCre : |C.re| ≤ ‖C‖ := Complex.abs_re_le_norm C
      have hSa : |S a| ≤ T := hTb a
      calc |C.re| * |S a| ≤ ‖C‖ * T :=
            mul_le_mul hCre hSa (abs_nonneg _) (norm_nonneg C)
      _ = ‖C‖ * T := rfl
    exact le_trans (le_abs_self _) h1
  have hF_int : Integrable (F C0) μ := by
    have hbound : ∀ a : α, ‖F C0 a‖ ≤ ‖f a‖ * Real.exp (‖C0‖ * T) := by
      intro a
      simp only [F, norm_mul]
      rw [Complex.norm_exp]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hexp_re_le C0 a)) (norm_nonneg _)
    refine (hfint.norm.mul_const (Real.exp (‖C0‖ * T))).mono'
      ((hf.mul (hcexp_meas C0)).aestronglyMeasurable) (ae_of_all _ fun a => ?_)
    simpa [mul_comm, mul_left_comm, mul_assoc] using hbound a
  -- measurability of the derivative
  have hF'_meas : AEStronglyMeasurable (F' C0) μ := by
    have hm : Measurable (F' C0) := by
      refine hf.mul ?_
      exact (hcexp_meas C0).mul
        (Complex.continuous_ofReal.measurable.comp hS |>.neg)
    exact hm.aestronglyMeasurable
  -- uniform derivative bound on the ball
  have hbound : ∀ᵐ a ∂μ, ∀ C ∈ s, ‖F' C a‖ ≤ ‖f a‖ * (T * Real.exp ((‖C0‖ + 1) * T)) := by
    refine ae_of_all _ fun a C hC => ?_
    have hCnorm : ‖C‖ ≤ ‖C0‖ + 1 := by
      have hlt : ‖C - C0‖ < 1 := by
        simpa [s, Metric.mem_ball, dist_eq_norm] using hC
      calc ‖C‖ = ‖(C - C0) + C0‖ := by ring_nf
        _ ≤ ‖C - C0‖ + ‖C0‖ := norm_add_le _ _
        _ ≤ 1 + ‖C0‖ := by linarith
        _ = ‖C0‖ + 1 := by ring
    have hre : (-C * (S a : ℂ)).re ≤ (‖C0‖ + 1) * T := by
      have h := hexp_re_le C a
      have hC0 : 0 ≤ ‖C0‖ + 1 := by positivity
      exact h.trans (mul_le_mul_of_nonneg_right hCnorm hT0)
    have hSle : ‖(S a : ℂ)‖ ≤ T := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hTb a
    simp only [F', norm_mul, norm_mul, norm_neg]
    rw [Complex.norm_exp]
    have h1 : Real.exp (-C * (S a : ℂ)).re ≤ Real.exp ((‖C0‖ + 1) * T) :=
      Real.exp_le_exp.mpr hre
    calc ‖f a‖ * (Real.exp (-C * (S a : ℂ)).re * ‖(S a : ℂ)‖)
        ≤ ‖f a‖ * (Real.exp ((‖C0‖ + 1) * T) * T) := by
          gcongr
      _ = ‖f a‖ * (T * Real.exp ((‖C0‖ + 1) * T)) := by ring
  have hbound_int : Integrable (fun a => ‖f a‖ * (T * Real.exp ((‖C0‖ + 1) * T))) μ :=
    hfint.norm.mul_const _
  -- pointwise derivative
  have hdiff : ∀ᵐ a ∂μ, ∀ C ∈ s, HasDerivAt (fun C => F C a) (F' C a) C := by
    refine ae_of_all _ fun a C _hC => ?_
    have hlin : HasDerivAt (fun C : ℂ => (-C) * (S a : ℂ)) (-(S a : ℂ)) C := by
      have h := (hasDerivAt_id C).neg.mul_const (S a : ℂ)
      simpa using h
    have hexp := (hasDerivAt_exp (𝕂 := ℂ) (x := -C * (S a : ℂ))).comp C hlin
    have hmul := hexp.const_mul (f a)
    simpa [F, F', Complex.exp_eq_exp_ℂ, mul_assoc, mul_left_comm, mul_comm] using hmul
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := F) (F' := F') (bound := fun a => ‖f a‖ * (T * Real.exp ((‖C0‖ + 1) * T)))
    hs hF_meas hF_int hF'_meas hbound hbound_int hdiff
  simpa [F, F'] using key.2

/-- Complex differentiability of `C ↦ ∫ a, f a * exp (-C * S a)`. -/
lemma trkX2_differentiableAt_integral_cexp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {S : α → ℝ} {f : α → ℂ} {C0 : ℂ}
    (hS : Measurable S) (hf : Measurable f)
    (hSb : ∃ T : ℝ, 0 ≤ T ∧ ∀ a, |S a| ≤ T) (hfint : Integrable f μ) :
    DifferentiableAt ℂ (fun C : ℂ => ∫ a, f a * Complex.exp (-C * (S a : ℂ)) ∂μ) C0 :=
  (trkX2_hasDerivAt_integral_cexp hS hf hSb hfint (C0 := C0)).differentiableAt

/-- Complex differentiability of `C ↦ C * ∫ a, f a * exp (-C * S a)`. -/
lemma trkX2_differentiableAt_mul_integral_cexp {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {S : α → ℝ} {f : α → ℂ} {C0 : ℂ}
    (hS : Measurable S) (hf : Measurable f)
    (hSb : ∃ T : ℝ, 0 ≤ T ∧ ∀ a, |S a| ≤ T) (hfint : Integrable f μ) :
    DifferentiableAt ℂ (fun C : ℂ => C * ∫ a, f a * Complex.exp (-C * (S a : ℂ)) ∂μ) C0 := by
  have hint := (trkX2_hasDerivAt_integral_cexp hS hf hSb hfint (C0 := C0)).differentiableAt
  have hid : DifferentiableAt ℂ (fun C : ℂ => C) C0 := differentiableAt_id
  exact hid.mul hint

/-- Complexification commutes with Bochner integration of a real function. -/
lemma trkX2_complexify_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Integrable f μ) :
    (∫ a, ((f a : ℝ) : ℂ) ∂μ) = ((∫ a, f a ∂μ : ℝ) : ℂ) := by
  have h := ContinuousLinearMap.integral_comp_comm (μ := μ) Complex.ofRealCLM hf
  simpa [Complex.ofRealCLM_apply] using h

/-- Complex exponential of a real multiple of a real number. -/
lemma trkX2_complex_exp_neg_mul_real (x s : ℝ) :
    Complex.exp (-((x : ℝ) : ℂ) * (s : ℂ)) = ((Real.exp (-x * s) : ℝ) : ℂ) := by
  have harg : -((x : ℝ) : ℂ) * (s : ℂ) = (((-x) * s : ℝ) : ℂ) := by
    push_cast
    ring
  rw [harg, ← Complex.ofReal_exp]

end VPFPChaos.Tracking.X2
