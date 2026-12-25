module

public import RieszChaos.ProofsB.InfoGram.EncounterVolume

/-! # Pull back a measurable crossing region along the exact flow -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set
open scoped ENNReal

/-- A uniform lower density bound on each factor turns a Lebesgue-volume
estimate at the crossing time into a lower bound under the initial law. -/
theorem w1_variant_encounter_pullback {σ : ℝ} {f : ℝ → Phase → ℝ}
    (Φ : ℝ → ℝ → Phase → Phase)
    (hp : MeasurePreserving (Φ σ 0) (vlasovMeasure f 0) (vlasovMeasure f σ))
    (hf : Measurable (f σ))
    {B : Set (Phase × Phase)} (hB : MeasurableSet B) {b m : ℝ} (hm : 0 ≤ m)
    (hV : ENNReal.ofReal b ≤ volume B)
    (hlow : ∀ p ∈ B, m ≤ f σ p.1 ∧ m ≤ f σ p.2) :
    let E := (Prod.map (Φ σ 0) (Φ σ 0)) ⁻¹' B
    MeasurableSet E ∧ ENNReal.ofReal (m*m*b) ≤
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) E := by
  have hp := hp.prod hp
  let E := (Prod.map (Φ σ 0) (Φ σ 0)) ⁻¹' B
  change MeasurableSet E ∧ _
  refine ⟨hB.preimage hp.measurable,?_⟩
  rw [hp.measure_preimage hB.nullMeasurableSet]
  have h' := tb_pair_lower hf hm hB hlow
  rw [ENNReal.ofReal_mul (mul_nonneg hm hm), ENNReal.ofReal_mul hm, mul_assoc]
  exact (show ENNReal.ofReal m * (ENNReal.ofReal m * ENNReal.ofReal b) ≤ _ from by gcongr).trans h'

end RieszChaos.ProofsB
