module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.InformationTheory.KullbackLeibler.ChainRule
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Gibbs variational inequality and the transfer inequality

For probability measures `μ ν` on a measurable space and a bounded measurable `V`,
`∫ V dμ ≤ KL(μ | ν) + log ∫ exp V dν` whenever `KL(μ | ν) ≠ ∞` (`gibbs_le`).

The transfer inequality of the paper (`eq:transfer`, `../VPFP-rev1.tex` L955-960) is
`transfer_le`: for measurable `0 ≤ W ≤ 1` with `∫ W dν > 0`,
`∫ W dμ ≤ (KL(μ | ν) + log 2) / log (1 + 1 / ∫ W dν)`. `integral_eq_zero_of_transfer_zero` is the
second assertion: `∫ W dν = 0` forces `∫ W dμ = 0`.

The proof of `gibbs_le` is the Gibbs inequality for `μ` and the tilted measure `ν.tilted V`,
using the chain rule `llr_tilted_right` of Mathlib.
-/

@[expose] public section

namespace VPFPChaos

open MeasureTheory InformationTheory Real
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α]

/-- A measurable function bounded in absolute value is integrable for a finite measure. -/
theorem integrable_of_measurable_bound {μ : Measure α} [IsFiniteMeasure μ] {V : α → ℝ}
    (hV : Measurable V) {C : ℝ} (hC : ∀ x, |V x| ≤ C) : Integrable V μ :=
  Integrable.of_bound hV.aestronglyMeasurable C (ae_of_all _ fun x => by
    simpa [Real.norm_eq_abs] using hC x)

/-- The exponential of a measurable bounded function is integrable for a finite measure. -/
theorem integrable_exp_of_measurable_bound {μ : Measure α} [IsFiniteMeasure μ] {V : α → ℝ}
    (hV : Measurable V) {C : ℝ} (hC : ∀ x, |V x| ≤ C) :
    Integrable (fun x => Real.exp (V x)) μ :=
  Integrable.of_bound (Real.measurable_exp.comp hV).aestronglyMeasurable (Real.exp C)
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hC x)))

/-- **Gibbs inequality** (variational form). For probability measures `μ ν` and a bounded
measurable `V` with `KL(μ | ν) ≠ ∞`: `∫ V dμ ≤ KL(μ | ν) + log ∫ exp V dν`. -/
theorem gibbs_le {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {V : α → ℝ} (hV : Measurable V) {C : ℝ} (hC : ∀ x, |V x| ≤ C)
    (hfin : klDiv μ ν ≠ ⊤) :
    ∫ x, V x ∂μ ≤ (klDiv μ ν).toReal + Real.log (∫ x, Real.exp (V x) ∂ν) := by
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.mp hfin
  have hVi : Integrable V μ := integrable_of_measurable_bound hV hC
  have hexp : Integrable (fun x => Real.exp (V x)) ν :=
    integrable_exp_of_measurable_bound hV hC
  have hZ : 0 < ∫ x, Real.exp (V x) ∂ν := integral_exp_pos hexp
  -- the tilted measure `ν.tilted V` is a probability measure equivalent to `ν`
  have : IsProbabilityMeasure (ν.tilted V) := isProbabilityMeasure_tilted hexp
  have hac' : μ ≪ ν.tilted V := hac.trans (absolutelyContinuous_tilted hexp)
  have h1 : ∫ x, llr μ (ν.tilted V) x ∂μ
      = ∫ x, llr μ ν x ∂μ - ∫ x, V x ∂μ + Real.log (∫ x, Real.exp (V x) ∂ν) :=
    integral_llr_tilted_right hac hVi hexp hint
  have h2 : Integrable (llr μ (ν.tilted V)) μ :=
    integrable_llr_tilted_right hac hVi hint hexp
  have h3 := integral_llr_add_sub_measure_univ_nonneg hac' h2
  have h4 := toReal_klDiv hac hint
  simp only [probReal_univ] at h3 h4
  linarith

/-- **Transfer inequality** (`eq:transfer`). For a measurable `0 ≤ W ≤ 1` with
`KL(μ | ν) ≠ ∞` and `0 < ∫ W dν`:
`∫ W dμ ≤ (KL(μ | ν) + log 2) / log (1 + 1 / ∫ W dν)`. -/
theorem transfer_le {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {W : α → ℝ} (hW : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (hW1 : ∀ x, W x ≤ 1)
    (hfin : klDiv μ ν ≠ ⊤) (hpos : 0 < ∫ x, W x ∂ν) :
    ∫ x, W x ∂μ ≤ ((klDiv μ ν).toReal + Real.log 2) / Real.log (1 + 1 / ∫ x, W x ∂ν) := by
  set m := ∫ x, W x ∂ν with hm
  set a := Real.log (1 + 1 / m) with ha_def
  have hm1 : 1 < 1 + 1 / m := by
    have : 0 < 1 / m := one_div_pos.mpr hpos
    linarith
  have ha : 0 < a := Real.log_pos hm1
  have hea : Real.exp a = 1 + 1 / m := Real.exp_log (by linarith)
  -- pointwise convexity bound `exp (a t) ≤ 1 + (exp a - 1) t` for `t ∈ [0,1]`
  have hconv : ∀ x, Real.exp (a * W x) ≤ 1 + (Real.exp a - 1) * W x := by
    intro x
    have ht0 := hW0 x
    have ht1 := hW1 x
    have key := convexOn_exp.2 (Set.mem_univ a) (Set.mem_univ (0 : ℝ)) ht0
      (by linarith : (0 : ℝ) ≤ 1 - W x) (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at key
    have : a * W x = W x * a := mul_comm _ _
    rw [this]
    nlinarith [key]
  have hWi : Integrable W ν := integrable_of_measurable_bound hW (C := 1)
    (fun x => by rw [abs_of_nonneg (hW0 x)]; exact hW1 x)
  have hexpW : Integrable (fun x => Real.exp (a * W x)) ν :=
    integrable_exp_of_measurable_bound (hW.const_mul a) (C := a) (fun x => by
      rw [abs_of_nonneg (mul_nonneg ha.le (hW0 x))]
      nlinarith [hW1 x, hW0 x])
  -- `∫ exp (a W) dν ≤ 1 + (exp a - 1) m = 2`
  have hint_le : ∫ x, Real.exp (a * W x) ∂ν ≤ ∫ x, (1 + (Real.exp a - 1) * W x) ∂ν :=
    integral_mono hexpW ((integrable_const _).add (hWi.const_mul _)) (fun x => hconv x)
  have hrhs : ∫ x, (1 + (Real.exp a - 1) * W x) ∂ν = 2 := by
    rw [integral_add (integrable_const _) (hWi.const_mul _), integral_const,
      integral_const_mul]
    have hm0 : m ≠ 0 := hpos.ne'
    have hcoef : (Real.exp a - 1) * m = 1 := by
      rw [hea, add_sub_cancel_left]
      field_simp
    simp only [probReal_univ, smul_eq_mul, one_mul]
    linarith [hcoef]
  have hZ2 : 0 < ∫ x, Real.exp (a * W x) ∂ν := integral_exp_pos hexpW
  have hlog : Real.log (∫ x, Real.exp (a * W x) ∂ν) ≤ Real.log 2 :=
    Real.log_le_log hZ2 (by linarith)
  -- Gibbs with `V = a W`
  have hbdd : ∀ x, |a * W x| ≤ a := fun x => by
    rw [abs_of_nonneg (mul_nonneg ha.le (hW0 x))]
    nlinarith [hW1 x, hW0 x]
  have hg := gibbs_le (μ := μ) (ν := ν) (hW.const_mul a) hbdd hfin
  rw [integral_const_mul] at hg
  have hKL : 0 ≤ (klDiv μ ν).toReal := ENNReal.toReal_nonneg
  rw [le_div_iff₀ ha]
  have : (∫ x, W x ∂μ) * a = a * ∫ x, W x ∂μ := mul_comm _ _
  linarith [hg, hlog]

/-- If `∫ W dν = 0` (with `0 ≤ W` measurable and `KL(μ | ν) ≠ ∞`), then `∫ W dμ = 0`. -/
theorem integral_eq_zero_of_transfer_zero {μ ν : Measure α} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {W : α → ℝ} (hW : Measurable W) (hW0 : ∀ x, 0 ≤ W x)
    (hW1 : ∀ x, W x ≤ 1) (hfin : klDiv μ ν ≠ ⊤) (h0 : ∫ x, W x ∂ν = 0) :
    ∫ x, W x ∂μ = 0 := by
  obtain ⟨hac, _⟩ := klDiv_ne_top_iff.mp hfin
  have hWi : Integrable W ν := integrable_of_measurable_bound hW (C := 1)
    (fun x => by rw [abs_of_nonneg (hW0 x)]; exact hW1 x)
  have hae : W =ᵐ[ν] 0 := (integral_eq_zero_iff_of_nonneg (fun x => hW0 x) hWi).mp h0
  have hae' : W =ᵐ[μ] 0 := hac.ae_eq hae
  rw [integral_congr_ae hae']
  simp

end VPFPChaos
