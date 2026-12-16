module

public import CoulombCutoff.Setting.PhaseSpace
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Holder

/-!
# Initial data classes

Realises `eq:data` of rev4 (R4.1.5; `IsShortDatum`, A.Set.11) and of rev3 (`IsLongDatum`,
A.Set.12), and the inclusion short ⊂ long (A.Set.13; rev3 remark after `eq:data`).
Lean form of the rev3 class: `⟨v⟩^{-n}`-decay and `|∇W|+|∇²W| ≲ W` with an existential constant;
`(f_in/W)^s ∈ C_b^{1,α}` as `C¹`, bounded with bounded derivative, `α`-Hölder derivative.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- rev4 `eq:data` (R4.1.5): positive `C²` probability density with exponential velocity moment
`≤ M` and `‖∇ log f‖, ‖∇² log f‖ ≤ B` (A.Set.11). -/
structure IsShortDatum (c M B : ℝ) (fin : Phase → ℝ) : Prop where
  /-- `c > 0`. -/
  c_pos : 0 < c
  /-- Positivity. -/
  pos : ∀ z, 0 < fin z
  /-- `C²` regularity. -/
  contDiff : ContDiff ℝ 2 fin
  /-- Integrability. -/
  integrable : Integrable fin
  /-- Probability density. -/
  integral_eq_one : ∫ z, fin z = 1
  /-- Exponential velocity moment, integrability. -/
  exp_integrable : Integrable (fun z => Real.exp (c * ‖z.2‖) * fin z)
  /-- Exponential velocity moment, bound. -/
  exp_moment_le : ∫ z, Real.exp (c * ‖z.2‖) * fin z ≤ M
  /-- `‖∇ log f‖ ≤ B`. -/
  grad_log_le : ∀ z, ‖fderiv ℝ (fun z => Real.log (fin z)) z‖ ≤ B
  /-- `‖∇² log f‖ ≤ B`. -/
  hess_log_le : ∀ z, ‖iteratedFDeriv ℝ 2 (fun z => Real.log (fin z)) z‖ ≤ B

/-- rev3 `eq:data` (A.Set.12): `fin` is a probability density admitting a positive `C²`
reference probability density `W` with `W ≲ ⟨v⟩^{-n}`, `|∇W| + |∇²W| ≲ W` and
`(fin/W)^s ∈ C_b^{1,α}` for all `s, α ∈ (0,1)`. -/
structure IsLongDatum (W : Phase → ℝ) (n : ℝ) (fin : Phase → ℝ) : Prop where
  /-- `n > 3`. -/
  n_gt : 3 < n
  /-- `W > 0`. -/
  W_pos : ∀ z, 0 < W z
  /-- `W` is `C²`. -/
  W_contDiff : ContDiff ℝ 2 W
  /-- `W` is a probability density. -/
  W_integrable : Integrable W
  /-- `∫ W = 1`. -/
  W_integral : ∫ z, W z = 1
  /-- `fin` is nonnegative. -/
  nonneg : ∀ z, 0 ≤ fin z
  /-- `fin` is integrable. -/
  integrable : Integrable fin
  /-- `∫ fin = 1`. -/
  integral_eq_one : ∫ z, fin z = 1
  /-- `W ≲ ⟨v⟩^{-n}`. -/
  W_decay : ∃ C : ℝ, ∀ z, W z ≤ C * Real.sqrt (1 + ‖z.2‖ ^ 2) ^ (-n)
  /-- `|∇W| ≲ W`. -/
  W_grad : ∃ C : ℝ, ∀ z, ‖fderiv ℝ W z‖ ≤ C * W z
  /-- `|∇²W| ≲ W`. -/
  W_hess : ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ 2 W z‖ ≤ C * W z
  /-- `(fin/W)^s ∈ C_b^{1,α}` for all `0 < s, α < 1`. -/
  holder : ∀ s : ℝ, 0 < s → s < 1 → ∀ α : NNReal, 0 < α → (α : ℝ) < 1 →
    ContDiff ℝ 1 (fun z => (fin z / W z) ^ s) ∧
    (∃ C : ℝ, ∀ z, |(fin z / W z) ^ s| ≤ C ∧ ‖fderiv ℝ (fun z => (fin z / W z) ^ s) z‖ ≤ C) ∧
    ∃ C : NNReal, HolderWith C α (fderiv ℝ (fun z => (fin z / W z) ^ s))

/-- rev3 remark after `eq:data` ("one can take `W = f_in`"): a short datum is a long datum with
`W = f_in`, for some `n > 3` (A.Set.13). -/
theorem IsShortDatum.isLongDatum {c M B : ℝ} {fin : Phase → ℝ} (h : IsShortDatum c M B fin) :
    ∃ n : ℝ, IsLongDatum fin n fin := by
  sorry

end CoulombCutoff
