module

public import VPFPChaos.Setting.Basic
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-!
# The noise: Wiener measure on paths in `ℝ³`

Decision C3 of `harness/DECISIONS.md`. The noise `B_i` of eq:sde is a standard Brownian motion
in `ℝ³`. It is modelled on the canonical space `C(ℝ≥0, Pos)` of continuous paths, with a
probability measure `W` under which the three coordinate processes are independent real
Brownian motions (Mathlib's `IsBrownianReal`, which includes `B_0 = 0` and continuous paths).
The noise of `N` particles is `Measure.pi (fun _ : Fin N => W)`, and the one-particle law uses
the same `W` (C7).

The existence of such `W` is not proved here; it is a separate milestone (`Infra/Wiener/`).
The theorem quantifies over all `W` with `IsWienerMeasure W`, so it has no hypothesis beyond
this one.

Main declarations: `coordProc`, `IsWienerMeasure`, `noiseAt`.
-/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- The `i`-th coordinate process of a path in `ℝ³`: `t ↦ w t i`. -/
def coordProc (i : Fin 3) (t : ℝ≥0) (w : C(ℝ≥0, Pos)) : ℝ := w t i

/-- `W` is the law of a standard Brownian motion in `ℝ³` on the canonical path space:
a probability measure under which the three coordinate processes are independent and each is
a real Brownian motion (`IsBrownianReal`: finite-dimensional laws of Brownian motion, `B_0 = 0`,
almost surely continuous paths). -/
structure IsWienerMeasure (W : Measure C(ℝ≥0, Pos)) : Prop where
  /-- `W` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure W
  /-- The three coordinate processes are independent. -/
  iIndepFun_coord : iIndepFun (fun (i : Fin 3) (w : C(ℝ≥0, Pos)) (t : ℝ≥0) => w t i) W
  /-- Each coordinate process is a real Brownian motion. -/
  isBrownianReal_coord : ∀ i : Fin 3, IsBrownianReal (coordProc i) W

/-- The noise path `w` evaluated at a real time `t ≥ 0` (paths are indexed by `ℝ≥0`;
the particle equations integrate over real times). For `t < 0` the value is `w 0`, which is
never used: all equations hold on `[0,T]`. -/
noncomputable def noiseAt (w : C(ℝ≥0, Pos)) (t : ℝ) : Pos := w t.toNNReal

end VPFPChaos
