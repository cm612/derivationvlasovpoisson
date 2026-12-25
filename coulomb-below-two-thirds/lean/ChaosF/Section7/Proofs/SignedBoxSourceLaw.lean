module
public import ChaosF.Section7.Proofs.SignedBoxProjectionMean

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 Classical

/-- For the source replacement test one may set a source to zero
outside the box. The law of each independent mark is still the
original law; the second moment can only decrease. -/
theorem signed_box_source_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (B : Set Ω) (hB : MeasurableSet B)
    (X : Ω → Phase) (hX : Measurable X) (hI : Integrable (fun z => ‖X z‖^2) μ)
    (p : ℝ) (hp : 0 ≤ p) :
    let Y := B.indicator X
    Measurable Y ∧ Integrable (fun z => ‖Y z‖^2) μ ∧
      (∫ z, ‖Y z‖^2 ∂μ) ≤ ∫ z, ‖X z‖^2 ∂μ ∧
      (∀ z∈B, Y z=X z) ∧ (∀ z∉B, Y z=0) ∧
      ‖(∫ z, rproj p (X z) ∂μ)-(∫ z, rproj p (Y z) ∂μ)‖ ≤ p*μ.real Bᶜ := by
  let Y := B.indicator X
  have hY : Measurable Y := hX.indicator hB
  have hYeq : (fun z => ‖Y z‖^2) = B.indicator (fun z => ‖X z‖^2) := by
    funext z
    by_cases hz : z∈B <;> simp [Y,hz]
  have hYi : Integrable (fun z => ‖Y z‖^2) μ := hYeq ▸ hI.indicator hB
  have hr : Measurable (rproj p) := by
    unfold rproj
    exact (measurable_const.min (measurable_const.div continuous_norm.measurable)).smul measurable_id
  have heq : (fun z => rproj p (Y z)) = B.indicator (fun z => rproj p (X z)) := by
    funext z
    by_cases hz : z∈B <;> simp [Y,hz,rproj]
  refine ⟨hY,hYi,integral_mono hYi hI (fun z => ?_),?_,?_,?_⟩
  · by_cases hz : z∈B <;> simp [Y,hz]
  · intro z hz
    simp [Y,hz]
  · intro z hz
    simp [Y,hz]
  · rw [heq]
    exact signed_box_projection_mean μ B hB _ (hr.comp hX) p hp
      (fun z => (signed_rproj_norm p hp (X z)).trans_le (min_le_left _ _))

end ChaosF.S7
