module

public import CoulombCutoff.Infra.VP.TimeReversal

/-! # `TheTail`: the datum class with tail bounds for `g` and its derivatives (Job T, T1)

Replaces `IsShortDatum` (Part A, `Setting/Data.lean`), whose `‖∇ log f‖ ≤ B` fails for the
thermal datum.  The field `le_exp` is the pointwise exponential tail (`exists_le_exp` of Part A,
now a field), `grad_le`, `hess_le` bound `Dg`, `D²g` by `G e^{-c|v|}`.  The constant `M` plays the
role of `M` of `IsShortDatum` in both `le_exp` and `exp_moment_le`. -/

@[expose] public section

namespace CoulombCutoff.Thp

open MeasureTheory Set Metric

/-- Tail datum: positive `C²` probability density with exponential velocity moment `≤ A`,
pointwise tail `g ≤ A e^{-c|v|}` and `‖Dg‖, ‖D²g‖ ≤ G e^{-c|v|}`. -/
structure TheTail (c A G : ℝ) (g : Phase → ℝ) : Prop where
  /-- `c > 0`. -/
  c_pos : 0 < c
  /-- Positivity. -/
  pos : ∀ z, 0 < g z
  /-- `C²` regularity. -/
  contDiff : ContDiff ℝ 2 g
  /-- Integrability. -/
  integrable : Integrable g
  /-- Probability density. -/
  integral_eq_one : ∫ z, g z = 1
  /-- Exponential velocity moment, integrability. -/
  exp_integrable : Integrable (fun z => Real.exp (c * ‖z.2‖) * g z)
  /-- Exponential velocity moment, bound. -/
  exp_moment_le : ∫ z, Real.exp (c * ‖z.2‖) * g z ≤ A
  /-- Pointwise tail. -/
  le_exp : ∀ z, g z ≤ A * Real.exp (-(c * ‖z.2‖))
  /-- `‖Dg‖ ≤ G e^{-c|v|}`. -/
  grad_le : ∀ z, ‖fderiv ℝ g z‖ ≤ G * Real.exp (-(c * ‖z.2‖))
  /-- `‖D²g‖ ≤ G e^{-c|v|}`. -/
  hess_le : ∀ z, ‖iteratedFDeriv ℝ 2 g z‖ ≤ G * Real.exp (-(c * ‖z.2‖))
  /-- `∇g ∈ L¹(Phase)` (added for Job T3: `∇ρ ∈ L¹` needs it; the thermal datum has it). -/
  grad_integrable : Integrable (fun z => ‖fderiv ℝ g z‖)

/-- Pointwise exponential velocity decay (replaces `IsShortDatum.exists_le_exp`; the constant is `M`
itself, the Harnack argument is no longer needed). -/
theorem TheTail.exists_le_exp (c M B : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ fin : Phase → ℝ, TheTail c M B fin →
      ∀ z : Phase, fin z ≤ A * Real.exp (-(c * ‖z.2‖)) := by
  refine ⟨max M 1, lt_max_of_lt_right one_pos, fun fin h z => ?_⟩
  exact (h.le_exp z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

/-- Velocity reflection of a tail datum (replaces `IsShortDatum.reflect`). -/
theorem TheTail.reflect {c M B : ℝ} {fin : Phase → ℝ} (h : TheTail c M B fin) :
    TheTail c M B (fun z => fin (z.1, -z.2)) := by
  have hfR : (fun z : Phase => fin (z.1, -z.2)) = fin ∘ phaseReflect := rfl
  refine ⟨h.c_pos, fun z => h.pos _, ?_, integrable_comp_phaseReflect h.integrable, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [hfR]; exact h.contDiff.comp phaseReflect.contDiff
  · rw [integral_comp_phaseReflect fin]; exact h.integral_eq_one
  · have := integrable_comp_phaseReflect h.exp_integrable
    simpa only [norm_neg] using this
  · have := integral_comp_phaseReflect (fun z : Phase => Real.exp (c * ‖z.2‖) * fin z)
    simp only [norm_neg] at this
    rw [this]; exact h.exp_moment_le
  · intro z
    simpa [phaseReflect_apply, norm_neg] using h.le_exp (phaseReflect z)
  · intro z
    rw [hfR, ← norm_iteratedFDeriv_one, LinearIsometryEquiv.norm_iteratedFDeriv_comp_right,
      norm_iteratedFDeriv_one]
    simpa [phaseReflect_apply, norm_neg] using h.grad_le (phaseReflect z)
  · intro z
    rw [hfR, LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
    simpa [phaseReflect_apply, norm_neg] using h.hess_le (phaseReflect z)

  · have := integrable_comp_phaseReflect h.grad_integrable
    refine this.congr (Filter.Eventually.of_forall fun z => ?_)
    show ‖fderiv ℝ fin (z.1, -z.2)‖ = ‖fderiv ℝ (fin ∘ phaseReflect) z‖
    rw [← norm_iteratedFDeriv_one, ← norm_iteratedFDeriv_one,
      LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
    rfl

end CoulombCutoff.Thp
