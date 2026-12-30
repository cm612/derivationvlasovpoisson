module

public import RieszChaos.ProofsB.Lead.CltTele1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Finset Filter Topology
open scoped BigOperators

namespace RieszChaos.ProofsB

universe u

variable {X : Type u} [MeasurableSpace X]

lemma clt_cint_bdd {ν : Measure X} [IsProbabilityMeasure ν] {f : X → ℂ} (hf : Measurable f)
    {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C) : Integrable f ν :=
  Integrable.mono' (integrable_const C) hf.aestronglyMeasurable (ae_of_all _ fun x => hb x)

/-- Fibre estimate: for a centred bounded `Y` with `∫Y² = s`,
`∫ e^{itY} · e^{t²s/2} = 1 + O(s t² · ...)` with explicit error. -/
lemma clt_fiber {μ : Measure X} [IsProbabilityMeasure μ] {Y : X → ℝ} (hY : Measurable Y)
    {C : ℝ} (hC0 : 0 ≤ C) (hb : ∀ x, |Y x| ≤ C) (h0 : ∫ x, Y x ∂μ = 0) (t : ℝ) :
    ‖(∫ x, Complex.exp (Complex.I * ((t * Y x : ℝ) : ℂ)) ∂μ) *
        ((Real.exp (t ^ 2 * (∫ x, Y x ^ 2 ∂μ) / 2) : ℝ) : ℂ) - 1‖
      ≤ 2 * Real.exp (t ^ 2 * (∫ x, Y x ^ 2 ∂μ) / 2) * (t ^ 2 * (∫ x, Y x ^ 2 ∂μ) / 2) ^ 2
        + 4 * Real.exp (t ^ 2 * (∫ x, Y x ^ 2 ∂μ) / 2) * |t| ^ 3 * ∫ x, |Y x| ^ 3 ∂μ := by
  obtain ⟨s, hs⟩ : ∃ s, s = ∫ x, Y x ^ 2 ∂μ := ⟨_, rfl⟩
  rw [← hs]
  have hs0 : 0 ≤ s := by rw [hs]; exact integral_nonneg fun x => sq_nonneg _
  have ha0 : 0 ≤ t ^ 2 * s / 2 := by positivity
  have hu : Measurable (fun x => t * Y x) := hY.const_mul t
  have hu' : Measurable (fun x => ((t * Y x : ℝ) : ℂ)) := Complex.measurable_ofReal.comp hu
  have hEm : Measurable (fun x => Complex.exp (Complex.I * ((t * Y x : ℝ) : ℂ))) :=
    Complex.measurable_exp.comp (measurable_const.mul hu')
  have hYi : Integrable Y μ := clt_integrable_bdd hY hb
  have hYi3 : Integrable (fun x => |Y x| ^ 3) μ := by
    refine clt_integrable_bdd ((continuous_abs.measurable.comp hY).pow_const 3) (C := C ^ 3) ?_
    intro x
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb x) 3
  have hsqm : Measurable (fun x => (((t * Y x) ^ 2 / 2 : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp (((hY.const_mul t).pow_const 2).div_const 2)
  -- the Taylor remainder
  obtain ⟨T, hTdef⟩ : ∃ T : X → ℂ, T = fun x =>
      Complex.exp (Complex.I * ((t * Y x : ℝ) : ℂ)) - 1 - Complex.I * ((t * Y x : ℝ) : ℂ)
        + (((t * Y x) ^ 2 / 2 : ℝ) : ℂ) := ⟨_, rfl⟩
  have e2 : ∀ x, (((t * Y x) ^ 2 / 2 : ℝ) : ℂ) = ((t * Y x : ℝ) : ℂ) ^ 2 / 2 := fun x => by
    push_cast; ring
  have hTb : ∀ x, ‖T x‖ ≤ 4 * |t| ^ 3 * |Y x| ^ 3 := by
    intro x
    have h := clt_cexp_bound (t * Y x)
    have e : |t * Y x| ^ 3 = |t| ^ 3 * |Y x| ^ 3 := by rw [abs_mul, mul_pow]
    rw [hTdef]
    show ‖Complex.exp (Complex.I * ((t * Y x : ℝ) : ℂ)) - 1 - Complex.I * ((t * Y x : ℝ) : ℂ)
        + (((t * Y x) ^ 2 / 2 : ℝ) : ℂ)‖ ≤ _
    rw [e2 x]
    calc _ ≤ 4 * |t * Y x| ^ 3 := h
      _ = 4 * |t| ^ 3 * |Y x| ^ 3 := by rw [e]; ring
  have hTm : Measurable T := by
    rw [hTdef]
    exact ((hEm.sub measurable_const).sub (measurable_const.mul hu')).add hsqm
  have hTi : Integrable T μ := clt_cint_bdd hTm (C := 4 * |t| ^ 3 * C ^ 3) (fun x => by
    refine (hTb x).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact pow_le_pow_left₀ (abs_nonneg _) (hb x) 3)
  have h1 : Integrable (fun x => Complex.I * ((t * Y x : ℝ) : ℂ)) μ :=
    ((hYi.const_mul t).ofReal).const_mul Complex.I
  have hsq_r : Integrable (fun x => (t * Y x) ^ 2 / 2) μ := by
    refine clt_integrable_bdd (((hY.const_mul t).pow_const 2).div_const 2) (C := (|t| * C) ^ 2 / 2) ?_
    intro x
    have hx : |t * Y x| ≤ |t| * C := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg t)
    rw [abs_of_nonneg (by positivity), ← sq_abs (t * Y x)]
    gcongr
  have hsqi : Integrable (fun x => (((t * Y x) ^ 2 / 2 : ℝ) : ℂ)) μ := hsq_r.ofReal
  have hR : Integrable (fun x => (1 : ℂ) + Complex.I * ((t * Y x : ℝ) : ℂ)
      - (((t * Y x) ^ 2 / 2 : ℝ) : ℂ)) μ :=
    ((integrable_const (1 : ℂ)).add h1).sub hsqi
  -- integrals of the linear and quadratic parts
  have hI1 : ∫ x, Complex.I * ((t * Y x : ℝ) : ℂ) ∂μ = 0 := by
    rw [integral_const_mul, integral_complex_ofReal, integral_const_mul, h0]
    simp
  have hI2 : ∫ x, (((t * Y x) ^ 2 / 2 : ℝ) : ℂ) ∂μ = ((t ^ 2 * s / 2 : ℝ) : ℂ) := by
    rw [integral_complex_ofReal]
    have hf : ∀ x, (t * Y x) ^ 2 / 2 = t ^ 2 / 2 * Y x ^ 2 := fun x => by ring
    simp_rw [hf]
    rw [integral_const_mul, ← hs]
    push_cast
    ring
  have hfun : (fun x => Complex.exp (Complex.I * ((t * Y x : ℝ) : ℂ))) = fun x => T x +
      ((1 : ℂ) + Complex.I * ((t * Y x : ℝ) : ℂ) - (((t * Y x) ^ 2 / 2 : ℝ) : ℂ)) := by
    funext x
    rw [hTdef]
    ring
  have hint : ∫ x, Complex.exp (Complex.I * ((t * Y x : ℝ) : ℂ)) ∂μ
      = ∫ x, T x ∂μ + (1 - ((t ^ 2 * s / 2 : ℝ) : ℂ)) := by
    have hA : Integrable (fun x => (1 : ℂ) + Complex.I * ((t * Y x : ℝ) : ℂ)) μ :=
      (integrable_const (1 : ℂ)).add h1
    rw [hfun, integral_add hTi hR]
    congr 1
    rw [integral_sub hA hsqi, integral_add (integrable_const (1 : ℂ)) h1, integral_const, hI1, hI2]
    simp
  have hTint : ‖∫ x, T x ∂μ‖ ≤ 4 * |t| ^ 3 * ∫ x, |Y x| ^ 3 ∂μ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have := integral_mono hTi.norm (hYi3.const_mul (4 * |t| ^ 3)) hTb
    rw [integral_const_mul] at this
    exact this
  have hrw : (∫ x, T x ∂μ + (1 - ((t ^ 2 * s / 2 : ℝ) : ℂ))) * ((Real.exp (t ^ 2 * s / 2) : ℝ) : ℂ) - 1
      = (((Real.exp (t ^ 2 * s / 2) * (1 - t ^ 2 * s / 2) - 1 : ℝ)) : ℂ)
        + ((Real.exp (t ^ 2 * s / 2) : ℝ) : ℂ) * ∫ x, T x ∂μ := by
    push_cast
    ring
  have hexp := clt_exp_aux ha0
  rw [hint, hrw]
  calc _ ≤ ‖(((Real.exp (t ^ 2 * s / 2) * (1 - t ^ 2 * s / 2) - 1 : ℝ)) : ℂ)‖
        + ‖((Real.exp (t ^ 2 * s / 2) : ℝ) : ℂ) * ∫ x, T x ∂μ‖ := norm_add_le _ _
    _ = |Real.exp (t ^ 2 * s / 2) * (1 - t ^ 2 * s / 2) - 1|
        + Real.exp (t ^ 2 * s / 2) * ‖∫ x, T x ∂μ‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le]
    _ ≤ 2 * Real.exp (t ^ 2 * s / 2) * (t ^ 2 * s / 2) ^ 2
        + Real.exp (t ^ 2 * s / 2) * (4 * |t| ^ 3 * ∫ x, |Y x| ^ 3 ∂μ) :=
        add_le_add hexp (mul_le_mul_of_nonneg_left hTint (Real.exp_pos _).le)
    _ = _ := by ring

end RieszChaos.ProofsB
