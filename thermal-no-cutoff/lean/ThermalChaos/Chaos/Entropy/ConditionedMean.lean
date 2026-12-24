module
public import ThermalChaos.Chaos.Prelude.Conditioning
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section
namespace ThermalChaos.ChaosProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem conditioned_ae_mem {α : Type*} [MeasurableSpace α] (P : Measure α)
    (G : Set α) (hG : MeasurableSet G) : ∀ᵐ x ∂conditioned P G, x ∈ G := by
  unfold conditioned
  exact Measure.ae_smul_measure (ae_restrict_mem hG) _

theorem conditioned_mean {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] (G : Set α) (hp : 0 < P G)
    (f : α → ℝ) (hf : IntegrableOn f G P) (hf0 : ∀ᵐ x ∂P.restrict G, 0 ≤ f x) :
    ∫ x, f x ∂conditioned P G =
      (P G).toReal⁻¹ * (∫⁻ x in G, ENNReal.ofReal (f x) ∂P).toReal := by
  unfold conditioned
  rw [integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,←ofReal_integral_eq_lintegral_ofReal hf hf0,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hf0)]

theorem conditioned_mean_le {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] (G : Set α) (hp : 0 < P G)
    (f : α → ℝ) (hf : IntegrableOn f G P) (hf0 : ∀ᵐ x ∂P.restrict G, 0 ≤ f x)
    (B : ℝ) (hB : 0 ≤ B)
    (h : ∫⁻ x in G, ENNReal.ofReal (f x) ∂P ≤ ENNReal.ofReal B * P G) :
    ∫ x, f x ∂conditioned P G ≤ B := by
  have hpn : 0 < (P G).toReal := ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  rw [conditioned_mean P G hp f hf hf0]
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hB] at ht
  calc
    _ ≤ (P G).toReal⁻¹ * (B*(P G).toReal) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by field_simp

end ThermalChaos.ChaosProofs
