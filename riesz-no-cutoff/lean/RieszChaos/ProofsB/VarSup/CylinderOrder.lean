module

public import RieszChaos.ProofsB.VarSup.ProjectionCut
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory

/-- If one probability measure integrates every nonnegative bounded continuous
test below another, the two measures coincide. -/
theorem varSup_cylinder_order {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ H : BoundedContinuousFunction E ℝ, (∀ x, 0 ≤ H x) →
      (∫ x, H x ∂μ) ≤ ∫ x, H x ∂ν) :
    μ = ν := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro H
  let C := BoundedContinuousFunction.const E ‖H‖
  have hplus : ∀ x, 0 ≤ (C + H) x := by
    intro x
    have hb := (neg_abs_le (H x)).trans' (neg_le_neg (H.norm_coe_le_norm x))
    change 0 ≤ ‖H‖ + H x
    linarith
  have hminus : ∀ x, 0 ≤ (C - H) x := by
    intro x
    change 0 ≤ ‖H‖ - H x
    exact sub_nonneg.mpr ((le_abs_self (H x)).trans (H.norm_coe_le_norm x))
  have h₁ := h (C + H) hplus
  have h₂ := h (C - H) hminus
  change (∫ x, ‖H‖ + H x ∂μ) ≤ ∫ x, ‖H‖ + H x ∂ν at h₁
  change (∫ x, ‖H‖ - H x ∂μ) ≤ ∫ x, ‖H‖ - H x ∂ν at h₂
  rw [integral_add (integrable_const _) (H.integrable μ),
    integral_add (integrable_const _) (H.integrable ν)] at h₁
  rw [integral_sub (integrable_const _) (H.integrable μ),
    integral_sub (integrable_const _) (H.integrable ν)] at h₂
  simp only [integral_const, probReal_univ, one_smul] at h₁ h₂
  exact le_antisymm (le_of_add_le_add_left h₁) (by linarith only [h₂])

/-- A common upper bound for all positive caps bounds the full integral. -/
theorem varSup_cylinder_cut_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : Integrable X μ) (hn : ∀ z, 0 ≤ X z) {c : ℝ}
    (h : ∀ K : ℝ, 0 < K → (∫ z, min (X z) K ∂μ) ≤ c) :
    (∫ z, X z ∂μ) ≤ c := by
  by_contra! hc
  obtain ⟨K, hK, hlt⟩ := varSup_projection_cut hX hn (sub_pos.mpr hc)
  rw [sub_sub_cancel] at hlt
  exact (not_lt_of_ge (h K hK)) hlt

end RieszChaos.ProofsB
