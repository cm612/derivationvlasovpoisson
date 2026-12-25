module
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set
open scoped ENNReal

/-- A joint measurable good event gives a measurable section on the
physical array. Choosing a fixed offset in the support avoids any
measurability assumption on an existential projection of the event. -/
theorem current_section_choice {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β) [IsProbabilityMeasure ν]
    (G : Set (β×α)) (hG : MeasurableSet G) (U : Set β)
    (hU : ∀ᵐ ξ ∂ν, ξ∈U) (b B : ℝ≥0∞) (hb : b<B)
    (hmass : (ν.prod μ) Gᶜ≤b) :
    ∃ ξ∈U,∃ H : Set α,MeasurableSet H ∧ μ Hᶜ≤B ∧ ∀ Z∈H,(ξ,Z)∈G := by
  let m := fun ξ : β=>μ ((fun Z : α=>(ξ,Z)) ⁻¹' Gᶜ)
  have hi : ∫⁻ ξ,m ξ ∂ν≤b := by
    unfold m
    rw [← Measure.prod_apply hG.compl]
    exact hmass
  have hξ : ∃ ξ∈U,m ξ≤B := by
    by_contra h
    have hl : ∀ᵐ ξ ∂ν,B≤m ξ := by
      filter_upwards [hU] with ξ hξ
      exact le_of_lt (lt_of_not_ge fun hle=>h ⟨ξ,hξ,hle⟩)
    have hle := (lintegral_mono_ae hl).trans hi
    have hB : (∫⁻ _ξ : β,B ∂ν)=B := by simp
    rw [hB] at hle
    exact (not_le_of_gt hb) hle
  obtain ⟨ξ,hξ,hmξ⟩ := hξ
  let H := (fun Z : α=>(ξ,Z)) ⁻¹' G
  refine ⟨ξ,hξ,H,hG.preimage (measurable_const.prodMk measurable_id),?_,fun Z hZ=>hZ⟩
  exact hmξ

end ChaosF.Proofs
