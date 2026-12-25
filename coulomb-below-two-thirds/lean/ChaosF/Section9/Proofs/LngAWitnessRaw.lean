module

public import ChaosF.Section9.Proofs.LngAWitnessTypes
public import ChaosF.Section9.Proofs.LngAWitnessChain

/-! # One-step and two-step extensions of a visit event -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set
open scoped ENNReal

lemma lngA_witness_short (ν : Measure Phase) [IsProbabilityMeasure ν] (S : Set Phase)
    (A B : Set (Phase × Phase)) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (a b : ℝ) (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b)
    (ha : ∀ z, ν {y | (z,y) ∈ A} ≤ ENNReal.ofReal a)
    (hb : ∀ z, ν {y | (z,y) ∈ B} ≤ ENNReal.ofReal b) (N : ℕ) :
    (N : ℝ)^2 * (Measure.pi (fun _ : Fin 2 => ν)
      {y | y 0 ∈ S ∧ (y 0,y 1) ∈ B}).toReal ≤ (N * (ν S).toReal) * (N*b) ∧
    (N : ℝ)^3 * (Measure.pi (fun _ : Fin 3 => ν)
      {y | y 0 ∈ S ∧ (y 0,y 1) ∈ A ∧ (y 1,y 2) ∈ B}).toReal ≤
        (N * (ν S).toReal) * ((N*a)*(N*b)) := by
  obtain ⟨h₂,h₃⟩ := lngA_secondary_chain ν S A B hA hB _ _ ha hb
  have h₂r := ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top ν S) ENNReal.ofReal_ne_top) h₂
  have h₃r := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (measure_ne_top ν S)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)) h₃
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hb₀] at h₂r
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha₀, ENNReal.toReal_ofReal hb₀] at h₃r
  constructor
  · exact (mul_le_mul_of_nonneg_left h₂r (by positivity : 0 ≤ (N:ℝ)^2)).trans_eq (by ring)
  · exact (mul_le_mul_of_nonneg_left h₃r (by positivity : 0 ≤ (N:ℝ)^3)).trans_eq (by ring)

end ChaosF.Proofs
