module

public import VPFPChaos.Tracking.H3.H3InitialZeroMain
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
# Monotonicity of Radon–Nikodym derivatives for measure domination

If `μ ≤ c • ν` and both `μ` and `ν` are absolutely continuous with respect to a
σ-finite measure `κ`, then `μ.rnDeriv κ ≤ c * ν.rnDeriv κ` almost everywhere
with respect to `κ`.  This is the measure-theoretic comparison used to transfer
the H3 initial density bounds from `α = 0` to the nonzero allowed values of `α`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- Domination of measures gives an a.e. domination of their Radon–Nikodym
derivatives with respect to any σ-finite reference measure. -/
lemma trkH3_rnDeriv_le_of_le {α : Type*} [MeasurableSpace α]
    {μ ν κ : Measure α} [SigmaFinite κ] {c : ℝ≥0∞}
    (hμ : μ ≪ κ) (hν : ν ≪ κ) (h : μ ≤ c • ν) :
    μ.rnDeriv κ ≤ᵐ[κ] (fun x => c * ν.rnDeriv κ x) := by
  have : SFinite μ := MeasureTheory.sfinite_of_absolutelyContinuous hμ
  have : SFinite ν := MeasureTheory.sfinite_of_absolutelyContinuous hν
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite
    (Measure.measurable_rnDeriv μ κ) ?_
  intro s hs _
  rw [Measure.setLIntegral_rnDeriv' hμ hs]
  have h2 : (∫⁻ x in s, c * ν.rnDeriv κ x ∂κ) =
      c * ∫⁻ x in s, ν.rnDeriv κ x ∂κ :=
    lintegral_const_mul _ (Measure.measurable_rnDeriv ν κ)
  rw [h2, Measure.setLIntegral_rnDeriv' hν hs]
  calc μ s ≤ (c • ν) s := h s
    _ = c * ν s := rfl

end VPFPChaos.Tracking.H3

namespace VPFPChaos.Tracking.H3

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- Domination `μ ≤ c • ν` of σ-finite measures gives a.e. domination of their
Radon–Nikodym derivatives with respect to any σ-finite reference measure, without
assuming absolute continuity of `ν`. -/
lemma trkH3_rnDeriv_le_of_le_sigma {α : Type*} [MeasurableSpace α]
    {μ ν κ : Measure α} [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite κ]
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤) (h : μ ≤ c • ν) :
    μ.rnDeriv κ ≤ᵐ[κ] (fun x => c * ν.rnDeriv κ x) := by
  have hμν : μ ≪ ν := Measure.absolutelyContinuous_of_le_smul h
  haveI : SigmaFinite (c • ν) := by
    rw [← MeasureTheory.withDensity_const c]
    exact SigmaFinite.withDensity_of_ne_top' (fun _ => hctop)
  have hle1 : μ.rnDeriv (c • ν) ≤ᵐ[c • ν] (fun _ => (1 : ℝ≥0∞)) :=
    Measure.rnDeriv_le_one_of_le h
  have hleν : μ.rnDeriv (c • ν) ≤ᵐ[ν] (fun _ => (1 : ℝ≥0∞)) :=
    (Measure.ae_ennreal_smul_measure_iff hc0).1 hle1
  have hsm := Measure.rnDeriv_smul_right_of_ne_top' μ ν hc0 hctop
  have h1 : μ.rnDeriv ν ≤ᵐ[ν] (fun _ => c) := by
    filter_upwards [hleν, hsm] with x hx1 hx2
    have hx1' : c⁻¹ * μ.rnDeriv ν x ≤ 1 := by
      rw [hx2] at hx1
      simpa [Pi.smul_apply, smul_eq_mul] using hx1
    calc μ.rnDeriv ν x = 1 * μ.rnDeriv ν x := (one_mul _).symm
      _ = (c * c⁻¹) * μ.rnDeriv ν x := by rw [ENNReal.mul_inv_cancel hc0 hctop]
      _ = c * (c⁻¹ * μ.rnDeriv ν x) := by rw [mul_assoc]
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left hx1' bot_le
      _ = c := mul_one c
  have htransfer : ∀ᵐ x ∂κ, ν.rnDeriv κ x ≠ 0 → μ.rnDeriv ν x ≤ c :=
    Measure.ae_rnDeriv_ne_zero_imp_of_ae (μ := ν) (ν := κ) h1
  have hchain := Measure.rnDeriv_mul_rnDeriv (κ := κ) hμν
  filter_upwards [hchain, htransfer] with x hxchain hxle
  rw [← hxchain]
  by_cases hz : ν.rnDeriv κ x = 0
  · simp [hz]
  · exact mul_le_mul_of_nonneg_right (hxle hz) bot_le

end VPFPChaos.Tracking.H3
