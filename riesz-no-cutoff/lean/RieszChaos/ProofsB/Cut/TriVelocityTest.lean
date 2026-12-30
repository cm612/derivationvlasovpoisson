module

public import RieszChaos.ProofsB.Cut.TriConfigurations
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped ENNReal

/-- Use rational tube witnesses to obtain a measurable velocity event. -/
noncomputable def cut_tri_velocity_test {V : Type*} (W D : V → Pos) (R : V → ℝ) (v : V) : ℝ≥0∞ :=
  by
    classical
    exact if ∃ t : ℚ, ‖W v + (t : ℝ) • D v‖ < R v then 1 else 0

theorem cut_tri_velocity_test_measurable {V : Type*} [MeasurableSpace V]
    {W D : V → Pos} {R : V → ℝ} (hW : Measurable W) (hD : Measurable D) (hR : Measurable R) :
    Measurable (cut_tri_velocity_test W D R) := by
  classical
  have hset : MeasurableSet {v : V | ∃ t : ℚ, ‖W v + (t : ℝ) • D v‖ < R v} := by
    rw [show {v : V | ∃ t : ℚ, ‖W v + (t : ℝ) • D v‖ < R v} =
      ⋃ t : ℚ, {v : V | ‖W v + (t : ℝ) • D v‖ < R v} by ext v; simp]
    exact MeasurableSet.iUnion fun t =>
      measurableSet_lt (hW.add (hD.const_smul (t : ℝ))).norm hR
  change Measurable (fun v => if ∃ t : ℚ, ‖W v + (t : ℝ) • D v‖ < R v then 1 else 0)
  exact Measurable.ite hset measurable_const measurable_const

/-- A strict real tube witness also gives a rational witness. -/
theorem cut_tri_velocity_test_one {V : Type*} (W D : V → Pos) (R : V → ℝ) (v : V)
    (h : ∃ t : ℝ, ‖W v + t • D v‖ < R v) :
    cut_tri_velocity_test W D R v = 1 := by
  classical
  let S := {t : ℝ | ‖W v + t • D v‖ < R v}
  have hS : IsOpen S := isOpen_lt (continuous_const.add (continuous_id.smul continuous_const)).norm
    continuous_const
  obtain ⟨t, ht⟩ := Rat.denseRange_cast.exists_mem_open hS h
  change (if ∃ t : ℚ, ‖W v + (t : ℝ) • D v‖ < R v then (1 : ℝ≥0∞) else 0) = 1
  exact if_pos ⟨t, ht⟩

end RieszChaos.ProofsB
