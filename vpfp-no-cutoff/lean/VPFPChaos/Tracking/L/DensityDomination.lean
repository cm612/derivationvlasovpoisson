module
public import VPFPChaos.Tracking.L.TruncatedCoulombKernel
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
# Block L: density bounds from domination by a constant multiple of volume

For the reference spatial laws, the available geometric estimate often takes the form of a
measure inequality `μ ≤ C • volume` rather than an explicit density.  This file converts
such domination into the `trkL_densityBoundedBy C μ` predicate used by the truncated-Coulomb
convergence lemma.  The proof uses Radon--Nikodym differentiation and truncates the
derivative at `C` so that the bound holds everywhere, not only almost everywhere.
-/

@[expose] public section

namespace VPFPChaos.Tracking

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

/-- A finite measure dominated by `C` times Lebesgue measure has a measurable density
bounded everywhere by `C`. -/
theorem trkL_densityBoundedBy_of_le_smul
    {μ : Measure Pos} {C : ℝ} (hC : 0 ≤ C) [IsFiniteMeasure μ]
    (hle : μ ≤ volume.withDensity (fun _ : Pos => ENNReal.ofReal C)) :
    trkL_densityBoundedBy C μ := by
  have hμvol : μ ≪ (volume : Measure Pos) :=
    (Measure.absolutelyContinuous_of_le hle).trans
      (MeasureTheory.withDensity_absolutelyContinuous volume (fun _ : Pos => ENNReal.ofReal C))
  have hEq : volume.withDensity (μ.rnDeriv volume) = μ :=
    Measure.withDensity_rnDeriv_eq μ volume hμvol
  have hbound_ae : μ.rnDeriv volume ≤ᵐ[volume] (fun _ : Pos => ENNReal.ofReal C) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite
      (Measure.measurable_rnDeriv μ volume) fun s hs hfin_s => ?_
    have h1 : ∫⁻ x in s, μ.rnDeriv volume x ∂(volume : Measure Pos) ≤ μ s :=
      Measure.setLIntegral_rnDeriv_le s
    have h2 : μ s ≤ ENNReal.ofReal C * (volume : Measure Pos) s := by
      have h := hle s
      rw [MeasureTheory.withDensity_apply _ hs] at h
      calc μ s ≤ ∫⁻ x in s, ENNReal.ofReal C ∂(volume : Measure Pos) := h
        _ = ENNReal.ofReal C * (volume : Measure Pos) s := setLIntegral_const _ _
    rw [setLIntegral_const]
    calc ∫⁻ x in s, μ.rnDeriv volume x ∂(volume : Measure Pos) ≤ μ s := h1
      _ ≤ ENNReal.ofReal C * (volume : Measure Pos) s := h2
  let ρ : Pos → ℝ := fun x => min ((μ.rnDeriv volume x).toReal) C
  have hρmeas : Measurable ρ := by
    have h1 : Measurable fun x : Pos => (μ.rnDeriv volume x).toReal :=
      ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv μ volume)
    exact h1.min measurable_const
  have hρbounds : ∀ x, 0 ≤ ρ x ∧ ρ x ≤ C := by
    intro x
    constructor
    · exact le_min ENNReal.toReal_nonneg hC
    · exact min_le_right _ _
  have hfun_ae : (fun x : Pos => ENNReal.ofReal (ρ x)) =ᵐ[volume] μ.rnDeriv volume := by
    filter_upwards [hbound_ae] with x hx
    have hxfin : μ.rnDeriv volume x ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx
    have h1 : (μ.rnDeriv volume x).toReal ≤ C := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hx
      simpa [ENNReal.toReal_ofReal hC] using this
    have hmin : ρ x = (μ.rnDeriv volume x).toReal := min_eq_left h1
    rw [hmin]
    exact ENNReal.ofReal_toReal hxfin
  refine ⟨ρ, hρmeas, hρbounds, ?_⟩
  rw [← hEq]
  exact (MeasureTheory.withDensity_congr_ae hfun_ae).symm

end VPFPChaos.Tracking
