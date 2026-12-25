module

public import ChaosF.Section7.Proofs.SignedClippedImpulse

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6

/-- Setting the clipped source to zero outside the phase box changes its
signed mean by at most the projection cap times the omitted probability.
The product law need not be renormalized. On a good realization the
sampled source values themselves are unchanged. -/
theorem signed_box_projection_mean {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (B : Set Ω) (hB : MeasurableSet B)
    (Y : Ω → Phase) (hY : Measurable Y) (p : ℝ) (hp : 0 ≤ p) (hcap : ∀ z, ‖Y z‖ ≤ p) :
    ‖(∫ z, Y z ∂μ)-(∫ z, B.indicator Y z ∂μ)‖ ≤ p*μ.real Bᶜ := by
  have hi : Integrable Y μ :=
    Integrable.of_bound hY.aestronglyMeasurable p (ae_of_all _ hcap)
  have hsI : Integrable (B.indicator Y) μ := hi.indicator hB
  have he : Y-B.indicator Y = Bᶜ.indicator Y := by
    funext z
    by_cases hz : z∈B <;> simp [hz]
  rw [← integral_sub hi hsI]
  change ‖∫ z, (Y-B.indicator Y) z ∂μ‖ ≤ _
  rw [he,integral_indicator hB.compl]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ _ : Ω in Bᶜ, p ∂μ := integral_mono hi.norm.integrableOn (integrable_const p)
      (fun z => hcap z)
    _ = _ := by rw [setIntegral_const,smul_eq_mul,mul_comm]

end ChaosF.S7
