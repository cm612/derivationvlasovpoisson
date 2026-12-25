module

public import ChaosF.Final.Proofs.WpoDefs

/-! # Job WPO, step W1: the centred kernel of `∇_v φ` is `weaCentred`; `scoreSumS (∇_v φ) = weaQ`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory InformationTheory Set
open scoped ENNReal ContDiff

/-- The integral against the density `f` (`initialMeasure`) is the integral against `g * f`. -/
theorem wpo_integral_initial {f : Phase → ℝ} (hf0 : ∀ z, 0 ≤ f z) (hm : Measurable f) (g : Phase → ℝ) :
    ∫ a, g a ∂(CoulombCutoff.initialMeasure f) = ∫ a, g a * f a := by
  unfold CoulombCutoff.initialMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (hm.ennreal_ofReal)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) g]
  congr 1
  funext a
  rw [ENNReal.toReal_ofReal (hf0 a), smul_eq_mul, mul_comm]

/-- The centring of a kernel under a density is `weaCentred`. -/
theorem wpo_centre_eq {f : Phase → ℝ} (hf0 : ∀ z, 0 ≤ f z) (hm : Measurable f) (F : Phase → Phase → ℝ)
    (z z' : Phase) :
    RepulsiveChaos.centreKernel (CoulombCutoff.initialMeasure f) F z z' = weaCentred f F z z' := by
  unfold RepulsiveChaos.centreKernel weaCentred
  simp only [wpo_integral_initial hf0 hm]
  have hD : ∫ a, (∫ b, F a b * f b) * f a = ∫ w, ∫ w', F w w' * f w * f w' := by
    congr 1
    funext a
    rw [← integral_mul_const]
    congr 1
    funext b
    ring
  rw [hD]

/-- The doubly centred kernel of `∇_v φ` under `f_t` is `weaCentred`. -/
theorem wpo_centredS_eq {f φ : ℝ → Phase → ℝ} (ζ : ℝ → ℝ) (β : ℝ) (N : ℕ) (t : ℝ)
    (hf0 : ∀ z, 0 ≤ f t z) (hm : Measurable (f t)) (z z' : Phase) :
    centredS (velocityGrad φ) f (coreForce ζ (coreRadius β N)) t z z' =
      weaCentred (f t) (weaPairKernel ζ β N (velocityGrad φ t)) z z' := by
  have hk : pairS (velocityGrad φ) (coreForce ζ (coreRadius β N)) t =
      weaPairKernel ζ β N (velocityGrad φ t) := by
    funext a b
    unfold pairS weaPairKernel
    exact real_inner_comm _ _
  unfold centredS
  rw [hk]
  exact wpo_centre_eq hf0 hm _ z z'

/-- The pair sum of `scoreSumS` for `∇_v φ` is `weaQ`. -/
theorem wpo_scoreSumS_eq {f φ : ℝ → Phase → ℝ} (ζ : ℝ → ℝ) (β : ℝ) {N : ℕ} (t : ℝ)
    (hf0 : ∀ z, 0 ≤ f t z) (hm : Measurable (f t)) (Z : Config N) :
    scoreSumS (velocityGrad φ) f (coreForce ζ (coreRadius β N)) t Z = weaQ ζ β f φ t Z := by
  unfold scoreSumS weaQ RepulsiveChaos.pairSum
  simp only [Finset.sum_filter, RepulsiveChaos.charge, wpo_centredS_eq ζ β N t hf0 hm]

end ChaosF.Proofs
