module

public import CoulombCutoff.Setting.PhaseSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# The Schur test

Infrastructure I3, node A.I3.8 (PLAN §3; E8). Realises the use of the Schur test in rev4 §4
(operator norm `‖T_H‖_{L²(μ)→L²(μ)} ≤ √(‖H‖_{row} ‖H‖_{col})`, the `‖H‖_{op}` entry of the
Giné--Latała--Zinn bound `eq:glz`; serves A.S4.6).
Lean form: abstract measure space `(α, μ)` (s-finite), kernel `H : α → α → ℝ`, with integrable
rows and columns (needed: Bochner integrals of non-integrable functions are `0`) and row and
column `L¹` bounds `A`, `B`; stated for the squared `L²` norm of the majorant (no integrability
assumption on `g`) and as an `eLpNorm` bound for the integral operator.

Main declarations: `lintegral_sq_schur_le`, `eLpNorm_integral_operator_le_of_schur`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]

/-- A.I3.8 (Schur, majorant form): if `∫ |H(z,·)| dμ ≤ A` for all `z` and `∫ |H(·,z')| dμ ≤ B`
for all `z'`, then `‖∫ |H(z,z')| |g(z')| dμ(z')‖²_{L²(dz)} ≤ A B ‖g‖²_{L²}` (as `lintegral`s). -/
theorem lintegral_sq_schur_le {H : α → α → ℝ} (hH : Measurable (Function.uncurry H)) {A B : ℝ}
    (hAi : ∀ z, Integrable (H z) μ) (hBi : ∀ z', Integrable (fun z => H z z') μ)
    (hA : ∀ z, ∫ z', |H z z'| ∂μ ≤ A) (hB : ∀ z', ∫ z, |H z z'| ∂μ ≤ B)
    {g : α → ℝ} (hg : Measurable g) :
    ∫⁻ z, ENNReal.ofReal ((∫ z', |H z z'| * |g z'| ∂μ) ^ 2) ∂μ ≤
      ENNReal.ofReal (A * B) * ∫⁻ z, ENNReal.ofReal (g z ^ 2) ∂μ := by
  sorry

/-- A.I3.8 (E8, Schur test): `‖T_H g‖_{L²(μ)} ≤ √(A B) ‖g‖_{L²(μ)}` for `T_H g(z) = ∫ H(z,z') g(z')
dμ(z')`. -/
theorem eLpNorm_integral_operator_le_of_schur {H : α → α → ℝ}
    (hH : Measurable (Function.uncurry H)) {A B : ℝ}
    (hAi : ∀ z, Integrable (H z) μ) (hBi : ∀ z', Integrable (fun z => H z z') μ)
    (hA : ∀ z, ∫ z', |H z z'| ∂μ ≤ A) (hB : ∀ z', ∫ z, |H z z'| ∂μ ≤ B)
    {g : α → ℝ} (hg : Measurable g) :
    eLpNorm (fun z => ∫ z', H z z' * g z' ∂μ) 2 μ ≤
      ENNReal.ofReal (Real.sqrt (A * B)) * eLpNorm g 2 μ := by
  sorry

end CoulombCutoff
