module

public import CoulombCutoff.Setting.PhaseSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Group.Prod

/-!
# Volume-preserving shears

Infrastructure I2, node A.I2.1 (PLAN §3). First step of the Liouville theorem (rev4 R4.2.2:
"the vector field of `eq:particles` has zero divergence, so `F_N` is constant along the flow"),
proved without differentiating the flow (the cutoff kernel is only Lipschitz): the two shears
`(x, v) ↦ (x + h v, v)` and `(x, v) ↦ (x, v + h G(x))` preserve Lebesgue measure on
`Phase = Pos × Pos` (Fubini and translation invariance).

Main declarations: `xShear`, `vShear`, `measurePreserving_xShear`, `measurePreserving_vShear`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The free-streaming shear `(x, v) ↦ (x + h v, v)` (A.I2.1). -/
def xShear (h : ℝ) (z : Phase) : Phase := (z.1 + h • z.2, z.2)

/-- The kick shear `(x, v) ↦ (x, v + h G(x))` (A.I2.1). -/
def vShear (h : ℝ) (G : Pos → Pos) (z : Phase) : Phase := (z.1, z.2 + h • G z.1)

/-- A.I2.1 (I2): free streaming preserves Lebesgue measure on `Phase`. -/
theorem measurePreserving_xShear (h : ℝ) : MeasurePreserving (xShear h) volume volume := by
  sorry

/-- A.I2.1 (I2): a kick by a measurable force field preserves Lebesgue measure on `Phase`. -/
theorem measurePreserving_vShear (h : ℝ) {G : Pos → Pos} (hG : Measurable G) :
    MeasurePreserving (vShear h G) volume volume := by
  sorry

end CoulombCutoff
