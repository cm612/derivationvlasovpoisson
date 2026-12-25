module

public import RieszChaos.ProofsB.InfoGram.EncounterVolume

/-! # Pull back a measurable crossing region along the exact flow -/

@[expose] public section
namespace RieszChaos
open MeasureTheory Set
open scoped ENNReal

/-- A uniform lower density bound on each factor turns a Lebesgue-volume
estimate at the crossing time into a lower bound under the initial law. -/
theorem infoGram_encounter_pullback {T σ : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedPropagatorData 2 T f) (h : PathLossProfile T f)
    (hσ : σ ∈ profileTimeInterval T)
    {B : Set (Phase × Phase)} (hB : MeasurableSet B) {b m : ℝ} (hm : 0 ≤ m)
    (hV : ENNReal.ofReal b ≤ volume B)
    (hlow : ∀ p ∈ B, m ≤ f σ p.1 ∧ m ≤ f σ p.2) :
    let E := (Prod.map (D.Φ σ 0) (D.Φ σ 0)) ⁻¹' B
    MeasurableSet E ∧ ENNReal.ofReal (m*m*b) ≤
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) E := by
  let p := D.frame.pushes_measure σ hσ
  have hp := p.prod p
  let E := (Prod.map (D.Φ σ 0) (D.Φ σ 0)) ⁻¹' B
  change MeasurableSet E ∧ _
  refine ⟨hB.preimage hp.measurable,?_⟩
  rw [hp.measure_preimage hB.nullMeasurableSet]
  have hf : Measurable (f σ) := (h.contDiff_two σ hσ).continuous.measurable
  have h' := tb_pair_lower hf hm hB hlow
  rw [ENNReal.ofReal_mul (mul_nonneg hm hm), ENNReal.ofReal_mul hm, mul_assoc]
  exact (show ENNReal.ofReal m * (ENNReal.ofReal m * ENNReal.ofReal b) ≤ _ from by gcongr).trans h'

end RieszChaos
