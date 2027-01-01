module

public import VPFPChaos.Tracking.Statements
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Interface A3: coupling bound for `K * (η - η')`

Target of `harness/tracking/PLAN.md`, block A3 (frozen `VPFP-tracking.tex`, L641--646):
for `1 < p < 3/2`, two probability measures `η, η'` on `ℝ³` with densities bounded by
`M` satisfy
`‖K * (η - η')‖_p ≤ C_p M^{1-1/p} (coupling cost)^{1/p}`,
where the coupling cost is the infimum of `∫ |x - y|^p` over couplings of `η` and `η'`.

The statement is purely a proposition (`def … : Prop`), with no proof.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Interface

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- The Coulomb field `K * η` of a measure `η` on `ℝ³`. -/
noncomputable def trkA3_field (η : Measure Pos) (x : Pos) : Pos :=
  ∫ y, kC (x - y) ∂η

/-- The `L^p` norm of a vector field on `ℝ³`, in `[0,∞]`. -/
noncomputable def trkA3_lp (p : ℝ) (F : Pos → Pos) : ℝ≥0∞ :=
  (∫⁻ x, ENNReal.ofReal (‖F x‖ ^ p)) ^ (1 / p)

/-- **Block A3** (TeX L641--646). For `1 < p < 3/2`, probability measures `η, η'` with
densities at most `M` obey the coupling bound for `K * (η - η')`. -/
def trkA3All : Prop :=
  ∀ (p : ℝ), 1 < p → p < 3 / 2 →
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : ℝ), 0 < M →
        ∀ (η η' : Measure Pos),
          IsProbabilityMeasure η → IsProbabilityMeasure η' →
          η ≤ ENNReal.ofReal M • (volume : Measure Pos) →
          η' ≤ ENNReal.ofReal M • (volume : Measure Pos) →
          trkA3_lp p (fun x => trkA3_field η x - trkA3_field η' x) ≤
            ENNReal.ofReal (C * M ^ (1 - 1 / p)) *
              (couplingCost (fun x y : Pos => ENNReal.ofReal (‖x - y‖ ^ p)) η η') ^ (1 / p)

end VPFPChaos.Tracking.Interface
