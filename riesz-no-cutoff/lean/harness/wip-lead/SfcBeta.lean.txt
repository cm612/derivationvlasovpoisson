module

public import RieszChaos.Soft.Setup
public import RieszChaos.Soft.Coefficient
public import Mathlib.Topology.Order.Compact
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Two-sided bounds on `β` for `theorem_soft` (SfcBeta)

For a `SoftSetup` on `[0,T0]`, the Landau coefficient `s ↦ I_s` is continuous
and strictly positive, so `β(t) = π ∫_0^t I_s ds` is bounded above and below
by linear functions of `t` on `[0,T0]`.
-/

@[expose] public section

open MeasureTheory Set

namespace RieszChaos.ProofsB

/-- `s ↦ I_s` is continuous on `[0,T0]` (transfer of the `Aux` continuity). -/
lemma sfc_landau_continuousOn {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0) :
    ContinuousOn (landauCoefficient f) (softTimeInterval T0) := by
  have heq : ∀ s, landauCoefficient f s = landauCoefficientAux f s := fun s => by
    simp [landauCoefficient, landauCoefficientAux, landauIntegrand, landauIntegrandAux,
      softPerpProjection, softPerpProjectionAux]
  exact (continuousOn_landauCoefficientAux hf hT0).congr (fun s _ => heq s)

/-- Upper bound: `β` is bounded on `[0,T0]`. -/
theorem sfc_beta_bdd {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds}
    {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ}
    (h : SoftSetup σ T0 χ B f fd) :
    ∃ M : ℝ, ∀ t ∈ softTimeInterval T0, softBeta f t ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T0)).exists_bound_of_continuousOn
    (continuousOn_softBeta h.limitingLegacy)
  refine ⟨M, fun t ht => ?_⟩
  have := hM t ht
  rw [Real.norm_eq_abs] at this
  exact le_trans (le_abs_self _) this

/-- Lower bound: `β(t) ≥ c t` on `[0,T0]` with `c > 0`. -/
theorem sfc_beta_lower {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds}
    {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ}
    (h : SoftSetup σ T0 χ B f fd) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ softTimeInterval T0, c * t ≤ softBeta f t := by
  have hT0 : 0 < T0 := h.hT0
  have hf : SoftProfileCoulomb T0 f := h.limitingLegacy
  have hcont : ContinuousOn (landauCoefficient f) (softTimeInterval T0) :=
    sfc_landau_continuousOn hf hT0
  have hne : (softTimeInterval T0).Nonempty := ⟨0, le_rfl, hT0.le⟩
  obtain ⟨s0, hs0, hmin⟩ :=
    (isCompact_Icc (a := (0:ℝ)) (b := T0)).exists_isMinOn hne hcont
  have hmpos : 0 < landauCoefficient f s0 := landauCoefficient_pos hf hs0
  refine ⟨Real.pi * landauCoefficient f s0, mul_pos Real.pi_pos hmpos, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := ht.1
  have htT : t ≤ T0 := ht.2
  have hsub : uIcc 0 t ⊆ softTimeInterval T0 := by
    rw [uIcc_of_le ht0]
    exact Icc_subset_Icc le_rfl htT
  have hint : IntervalIntegrable (landauCoefficient f) (volume : Measure ℝ) 0 t :=
    (hcont.mono hsub).intervalIntegrable
  have hle : ∫ s in (0:ℝ)..t, landauCoefficient f s0 ≤
      ∫ s in (0:ℝ)..t, landauCoefficient f s := by
    apply intervalIntegral.integral_mono_on ht0 intervalIntegrable_const hint
    intro s hs
    exact isMinOn_iff.1 hmin s ⟨hs.1, hs.2.trans htT⟩
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
  unfold softBeta
  have hpi := mul_le_mul_of_nonneg_left hle Real.pi_pos.le
  linarith

end RieszChaos.ProofsB
