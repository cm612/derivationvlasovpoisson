module

public import VPFPChaos.Tracking.Interface.X3
public import VPFPChaos.Tracking.Interface.F1
public import VPFPChaos.Tracking.Interface.R1
public import VPFPChaos.Tracking.Interface.H4
public import VPFPChaos.Tracking.A3.Witness

/-!
# X3 support: a smooth radial mollifier witness

The unconditioned final claims of `AllClaims` quantify over no mollifier, while the
auxiliary stopping statements are proved for an arbitrary mollifier of the relevant
predicate.  This module records conversions between the predicate copies used by X1,
F1, R1 and H4, and instantiates them with the explicit smooth radial probability
density `trkA3_mollifier` whose support lies in the closed half-ball.

Main declarations: `trkX3_mollifier_exists`,
`trkX3_mollifier_exists_R1`, `trkX3_mollifier_exists_H4`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X3

open CoulombCutoff MeasureTheory Set Classical
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- A mollifier for `trkA2` is a mollifier for X1. -/
lemma trkX3_mollifier_of_A2 {φ : Pos → ℝ} (h : trkA2_Mollifier φ) :
    trkX1_Mollifier φ where
  nonneg := h.2.1
  radial := h.2.2.1
  contDiff := h.1
  support := h.2.2.2.1
  integral := h.2.2.2.2

/-- The X1 mollifier predicate is the F1 mollifier predicate. -/
lemma trkX3_mollifier_of_X1 {φ : Pos → ℝ} (h : trkX1_Mollifier φ) :
    trkF1_Mollifier φ where
  nonneg := h.nonneg
  radial := h.radial
  contDiff := h.contDiff
  support := h.support
  integral := h.integral

/-- An X1 mollifier is an H4 mollifier. -/
lemma trkX3_mollifier_of_X1_H4 {φ : Pos → ℝ} (h : trkX1_Mollifier φ) :
    trkH4_Mollifier φ where
  nonneg := h.nonneg
  radial := h.radial
  contDiff := h.contDiff
  support := h.support
  integral := h.integral

/-- An X1 mollifier satisfies the explicit R1 mollifier predicate. -/
lemma trkX3_mollifier_R1_of_X1 {φ : Pos → ℝ} (h : trkX1_Mollifier φ) :
    trkR1IsMollifier φ := by
  refine ⟨h.contDiff, h.nonneg, h.integral, ?_, h.radial⟩
  intro x hx
  by_contra hne
  have hle : ‖x‖ ≤ 1 / 2 := h.support x hne
  linarith

/-- **Existence of a mollifier for X1/F1.** -/
theorem trkX3_mollifier_exists : ∃ φ : Pos → ℝ, trkX1_Mollifier φ := by
  obtain ⟨φ, hφ⟩ := VPFPChaos.Tracking.A3.trkA3_exists_mollifier
  exact ⟨φ, trkX3_mollifier_of_A2 hφ⟩

/-- **Existence of a mollifier for F1.** -/
theorem trkX3_mollifier_exists_F1 : ∃ φ : Pos → ℝ, trkF1_Mollifier φ := by
  obtain ⟨φ, hφ⟩ := trkX3_mollifier_exists
  exact ⟨φ, trkX3_mollifier_of_X1 hφ⟩

/-- **Existence of a mollifier for H4.** -/
theorem trkX3_mollifier_exists_H4 : ∃ φ : Pos → ℝ, trkH4_Mollifier φ := by
  obtain ⟨φ, hφ⟩ := trkX3_mollifier_exists
  exact ⟨φ, trkX3_mollifier_of_X1_H4 hφ⟩

/-- **Existence of a mollifier for R1.** -/
theorem trkX3_mollifier_exists_R1 : ∃ φ : Pos → ℝ, trkR1IsMollifier φ := by
  obtain ⟨φ, hφ⟩ := trkX3_mollifier_exists
  exact ⟨φ, trkX3_mollifier_R1_of_X1 hφ⟩

end VPFPChaos.Tracking.X3
