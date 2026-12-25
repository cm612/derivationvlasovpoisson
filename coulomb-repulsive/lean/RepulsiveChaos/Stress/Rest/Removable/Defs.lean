module
public import RepulsiveChaos.Stress.Setting

/-! # Removable work: definitions moved verbatim from `Stress/Work.lean` (which imports this file). -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal

noncomputable def freeCoordinate (T t : ℝ) (z : Phase) : Phase :=
  (T⁻¹ • (z.1-t • z.2),z.2)

noncomputable def phaseEuclideanNorm (z : Phase) : ℝ :=
  Real.sqrt (‖z.1‖^2+‖z.2‖^2)

noncomputable def positiveBump (z : Phase) : ℝ :=
  Real.exp (-Real.sqrt (1+(phaseEuclideanNorm z)^2))

structure RemovableBumps where
  m : ℕ
  center : Fin m → Phase
  removal : Fin m → ℝ
  bump : Fin m → Phase → ℝ

def RemovableBumps.Valid (p : StressParams) (C : ℝ) (b : RemovableBumps) : Prop :=
  b.m ≤ p.k ∧ (∀ i, b.removal i ∈ Icc 0 p.T) ∧
  (∀ i j, i ≠ j → 1 ≤ phaseEuclideanNorm (b.center i-b.center j)) ∧
  ∀ i, ContDiff ℝ 3 (b.bump i) ∧
    (∀ z, 20 < phaseEuclideanNorm z → b.bump i z=0) ∧
    ∀ z j, j ≤ 3 → ‖iteratedFDeriv ℝ j (b.bump i) z‖ ≤ C

noncomputable def removableTest (p : StressParams) (b : RemovableBumps) (tz : ℝ × Phase) : ℝ :=
  ∑ i, if tz.1 < b.removal i then b.bump i (freeCoordinate p.T tz.1 tz.2-b.center i) else 0

noncomputable def removableMajorant (p : StressParams) (b : RemovableBumps) (tz : ℝ × Phase) : ℝ :=
  ∑ i, if tz.1 < b.removal i then positiveBump (freeCoordinate p.T tz.1 tz.2-b.center i) else 0

/-- Nominal block length rather than shortened prefix, measured in stress
units. D15 used T_actual≥k and normalized the bump by T_actual; B8 actually
needs T_nominal≥k for arbitrary capped prefixes. This additional interface
does not change the previously approved D15 statement. -/
noncomputable def nominalRemovableTest (Tnom : ℝ) (b : RemovableBumps)
    (tz : ℝ × Phase) : ℝ :=
  ∑ i, if tz.1 < b.removal i then b.bump i (freeCoordinate Tnom tz.1 tz.2-b.center i) else 0

end RepulsiveChaos
