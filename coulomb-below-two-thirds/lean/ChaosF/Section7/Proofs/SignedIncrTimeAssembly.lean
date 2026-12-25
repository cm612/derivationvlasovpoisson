module

public import ChaosF.Section6.Proofs.FrozenMeanFubini
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory

/-- An absolute spatial envelope on the encounter times implies an
absolute first moment of the integrated conditional increment. -/
theorem signed_incr_abs_time_assembly {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure ν] [SigmaFinite μ]
    (τ : Measure ℝ) [SigmaFinite τ] (G : (X×Y)×ℝ → ℝ)
    (hG : Integrable G ((μ.prod ν).prod τ)) (S : Set ℝ) (hS : MeasurableSet S)
    (hSf : τ S ≠ ⊤) (C : ℝ)
    (hf : ∀ᵐ t ∂τ, ∀ᵐ y ∂ν, (∫ x, |G ((x,y),t)| ∂μ) ≤ S.indicator (fun _ => C) t) :
    (∫ xy, |∫ t, G (xy,t) ∂τ| ∂(μ.prod ν)) ≤ C*τ.real S := by
  let R := S.indicator (fun _ : ℝ => C)
  have hR : Integrable R τ := (integrable_indicator_iff hS).mpr (integrableOn_const hSf)
  have hab : Integrable (fun p => |G p|) ((μ.prod ν).prod τ) := hG.abs
  have hmajor : Integrable (fun t => ∫ xy, |G (xy,t)| ∂(μ.prod ν)) τ := hab.integral_prod_right
  have hsec : ∀ᵐ t ∂τ, Integrable (fun xy : X×Y => |G (xy,t)|) (μ.prod ν) := hab.swap.prod_right_ae
  have hbound : (∫ t, (∫ xy, |G (xy,t)| ∂(μ.prod ν)) ∂τ) ≤ ∫ t, R t ∂τ := by
    apply integral_mono_ae hmajor hR
    filter_upwards [hsec,hf] with t hi ht
    rw [integral_prod_symm _ hi]
    exact (integral_mono_ae hi.integral_prod_right (integrable_const (R t)) ht).trans_eq (by simp)
  calc
    _ ≤ ∫ xy, (∫ t, |G (xy,t)| ∂τ) ∂(μ.prod ν) :=
      integral_mono_ae hG.integral_prod_left.abs hab.integral_prod_left
        (Filter.Eventually.of_forall (fun _ => abs_integral_le_integral_abs))
    _ = ∫ t, (∫ xy, |G (xy,t)| ∂(μ.prod ν)) ∂τ := integral_integral_swap hab
    _ ≤ _ := hbound.trans_eq (by unfold R; rw [integral_indicator hS,integral_const]; simp [smul_eq_mul,mul_comm])

/-- For the signed moment, take the conditional cancellation *before*
using the encounter-time support. -/
theorem signed_incr_signed_time_assembly {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure ν] [SigmaFinite μ]
    (τ : Measure ℝ) [SigmaFinite τ] (G : (X×Y)×ℝ → ℝ)
    (hG : Integrable G ((μ.prod ν).prod τ)) (S : Set ℝ) (hS : MeasurableSet S)
    (hSf : τ S ≠ ⊤) (C : ℝ)
    (hf : ∀ᵐ t ∂τ, ∀ᵐ y ∂ν, |∫ x, G ((x,y),t) ∂μ| ≤ S.indicator (fun _ => C) t) :
    |∫ xy, (∫ t, G (xy,t) ∂τ) ∂(μ.prod ν)| ≤ C*τ.real S := by
  let R := S.indicator (fun _ : ℝ => C)
  have hR : Integrable R τ := (integrable_indicator_iff hS).mpr (integrableOn_const hSf)
  exact (S6.frozen_signed_time_assembly μ ν τ G hG R hR hf).trans_eq
    (by unfold R; rw [integral_indicator hS,integral_const]; simp [smul_eq_mul,mul_comm])

end ChaosF.S7
