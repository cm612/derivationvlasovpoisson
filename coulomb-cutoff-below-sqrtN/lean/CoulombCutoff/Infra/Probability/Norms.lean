module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The four norms of a kernel in `eq:glz`

Realises the norms of rev4 `eq:glz` (R4.3.2; node A.I6.6) for a symmetric kernel `H` on `α × α`
and a probability measure `μ`: `‖H‖₂` (in `L²(μ ⊗ μ)`), `‖H‖_op` (operator norm of
`g ↦ ∫ H(·, z') g(z') dμ(z')` on `L²(μ)`), `‖H‖_{row,2}` (`sup_z (∫ H(z,z')² dμ(z'))^{1/2}`) and
`‖H‖_∞` (pointwise supremum).
Differs from the paper: values in `ℝ≥0∞` (so that infinite norms make the inequalities trivial);
the sup norm is the pointwise supremum, which dominates the essential supremum, so the
inequalities proved with it are slightly weaker than with the essential one; the operator-norm sup
is over measurable `g` with `‖g‖_{L²(μ)} ≤ 1`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α]

/-- `‖H‖₂ = ‖H‖_{L²(μ ⊗ μ)}` (A.I6.6). -/
noncomputable def HNorm2 (μ : Measure α) (H : α → α → ℝ) : ℝ≥0∞ :=
  eLpNorm (fun p : α × α => H p.1 p.2) 2 (μ.prod μ)

/-- `‖H‖_{op}`: operator norm of `g ↦ ∫ H(·, z') g(z') dμ(z')` on `L²(μ)` (A.I6.6). -/
noncomputable def opNormL2 (μ : Measure α) (H : α → α → ℝ) : ℝ≥0∞ :=
  ⨆ (g : α → ℝ) (_ : Measurable g) (_ : eLpNorm g 2 μ ≤ 1),
    eLpNorm (fun z => ∫ z', H z z' * g z' ∂μ) 2 μ

/-- `‖H‖_{row,2} = sup_z (∫ H(z, z')² dμ(z'))^{1/2}` (A.I6.6). -/
noncomputable def rowNorm (μ : Measure α) (H : α → α → ℝ) : ℝ≥0∞ :=
  ⨆ z, eLpNorm (fun z' => H z z') 2 μ

/-- `‖H‖_∞ = sup_{z,z'} |H(z, z')|` (A.I6.6). -/
noncomputable def supNorm (H : α → α → ℝ) : ℝ≥0∞ :=
  ⨆ (z : α) (z' : α), ‖H z z'‖ₑ

end CoulombCutoff
