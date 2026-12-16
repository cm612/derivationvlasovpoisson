module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Phase space

Realises the setting of rev4 §1 and rev3 §1 (`z = (x, v)`, `d(z, z')`), nodes A.Set.1, A.Set.2.
Differs from the paper: none; `phaseDist` is the paper's `d(z,z') = |x - x'| + |v - v'|`
(sum), not the product (max) norm of `Phase`.

Main declarations: `Pos`, `Phase`, `Config`, `phaseDist`.
-/

@[expose] public section

namespace CoulombCutoff

/-- Physical space `ℝ³` (A.Set.1). -/
abbrev Pos := EuclideanSpace ℝ (Fin 3)

/-- Phase space `ℝ³ × ℝ³`, points `z = (x, v)` (A.Set.1). -/
abbrev Phase := Pos × Pos

/-- Configurations of `N` particles in phase space (A.Set.1). -/
abbrev Config (N : ℕ) := Fin N → Phase

/-- The paper's distance `d(z, z') = |x - x'| + |v - v'|` on phase space (rev3 §1; A.Set.2). -/
noncomputable def phaseDist (z z' : Phase) : ℝ := ‖z.1 - z'.1‖ + ‖z.2 - z'.2‖

end CoulombCutoff
