module

public import RieszChaos.Soft.Setup
public import RieszChaos.ProofsB.SoftFlowTransport
public import RieszChaos.ProofsB.SoftPositivity
public import RieszChaos.Setting.Measures

/-!
# Probability facts for the total-variation half of `theorem_soft` (SfcProb)

For a `SoftSetup` and `t ∈ [0,T0]`, every regularised one-particle density
`fd N t` is a probability density (positivity from `positive_at`, unit mass
from mass conservation), and every particle law `particleLaw (S N) (f 0) t`
is a probability measure (pushforward of the probability `f_0^{⊗N}`).
-/

@[expose] public section

open MeasureTheory

namespace RieszChaos.ProofsB

/-- Every regularised one-particle density `fd N t` is a probability measure
for `t ∈ [0,T0]`. -/
theorem sfc_prob_one {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds}
    {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ}
    (h : SoftSetup σ T0 χ B f fd) {t : ℝ} (ht : t ∈ softTimeInterval T0) (N : ℕ) :
    IsProbabilityMeasure (oneParticleMeasure (fd N t)) := by
  have hint : Integrable (fd N t) (volume : Measure Phase) :=
    (h.regularised.toSoftRegularisedFamily.classical N).integrable t ht
  have hnn : ∀ z : Phase, 0 ≤ fd N t z := fun z =>
    le_of_lt (SoftRegularisedFamilyBounded.positive_at h.cutoff h.regularised N ht z)
  have hone : ∫ z : Phase, fd N t z ∂(volume : Measure Phase) = 1 :=
    SoftSetup.regularised_integral_eq_one h N ht
  exact isProbabilityMeasure_oneParticleMeasure hint hnn hone

/-- Every particle law `particleLaw (S N) (f 0) t` is a probability measure. -/
theorem sfc_prob_particle {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds}
    {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ}
    (h : SoftSetup σ T0 χ B f fd)
    (S : (N : ℕ) → ℝ → Config N → Config N) (t : ℝ) (N : ℕ) :
    IsProbabilityMeasure (particleLaw (S N) (f 0) t) :=
  isProbabilityMeasure_particleLaw (softInitialProductLaw_isProbability h N) (S N) t

end RieszChaos.ProofsB
