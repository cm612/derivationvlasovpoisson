module
public import ChaosF.Section7.Proofs.SignedBoxProjectionMean
public import ChaosF.Section7.Proofs.SignedProjectionLoss

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6

/-- Changing the true one-mark mean to the clipped, box-restricted mean
pays the second-moment clipping loss plus the omitted box probability.
No renormalization of the coarse mark law occurs. -/
theorem signed_near_mean_correction {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (Q : Set α) (hQ : MeasurableSet Q)
    (X : α → Phase) (hXm : Measurable X) (hX : Integrable X μ)
    (hX₂ : Integrable (fun z => ‖X z‖^2) μ) (p : ℝ) (hp : 0 < p) :
    ‖(∫ z, rproj p (Q.indicator X z) ∂μ)-(∫ z, X z ∂μ)‖ ≤
      (∫ z, ‖X z‖^2 ∂μ)/p+p*μ.real Qᶜ := by
  let Y := fun z => rproj p (X z)
  have hYm : Measurable Y := by
    unfold Y rproj
    exact (measurable_const.min (measurable_const.div hXm.norm)).smul hXm
  have hY (z) : ‖Y z‖≤p := (signed_rproj_norm p hp.le (X z)).trans_le (min_le_left _ _)
  have hYi : Integrable Y μ := Integrable.of_bound hYm.aestronglyMeasurable p (ae_of_all _ hY)
  have he : (fun z => rproj p (Q.indicator X z)) = Q.indicator Y := by
    funext z
    by_cases hz : z∈Q <;> simp [Y,hz,rproj]
  rw [he,norm_sub_rev]
  have h := signed_projection_mean_change μ p hp X hX hYi hX₂
  have hb := signed_box_projection_mean μ Q hQ Y hYm p hp.le hY
  calc
    _ ≤ ‖(∫ z, X z ∂μ)-(∫ z, Y z ∂μ)‖+
      ‖(∫ z, Y z ∂μ)-(∫ z, Q.indicator Y z ∂μ)‖ := by
      rw [← sub_add_sub_cancel (∫ z, X z ∂μ) (∫ z, Y z ∂μ) (∫ z, Q.indicator Y z ∂μ)]
      exact norm_add_le _ _
    _ ≤ _ := add_le_add h hb

end ChaosF.S7
