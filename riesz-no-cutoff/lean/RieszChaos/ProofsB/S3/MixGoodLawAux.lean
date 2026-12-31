module

public import RieszChaos.ProofsB.S3.MixGoodBasic

/-!
# Elementary integral identities for nonnegative densities

Rewrites integrals against `vlasovMeasure f t` as Lebesgue integrals against
the density `f t`, for any continuous nonnegative density (no strict
positivity).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators

namespace RieszChaos.ProofsB

open RieszChaos

lemma mix_vlasov_density_measurable {T : ℝ} {f : ℝ → Phase → ℝ}
    (hcont : ∀ t ∈ profileTimeInterval T, Continuous (f t)) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) :
    Measurable (fun z : Phase => ENNReal.ofReal (f t z)) :=
  ((hcont t ht).measurable).ennreal_ofReal

lemma mix_vlasov_integral {T : ℝ} {f : ℝ → Phase → ℝ}
    (hcont : ∀ t ∈ profileTimeInterval T, Continuous (f t))
    (hnonneg : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 ≤ f t z)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (g : Phase → E) :
    ∫ z, g z ∂(vlasovMeasure f t) = ∫ z, f t z • g z ∂(volume : Measure Phase) := by
  unfold vlasovMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (mix_vlasov_density_measurable hcont ht)
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top) g]
  congr 1
  funext z
  rw [ENNReal.toReal_ofReal (hnonneg t ht z)]

lemma mix_vlasov_integrable_iff {T : ℝ} {f : ℝ → Phase → ℝ}
    (hcont : ∀ t ∈ profileTimeInterval T, Continuous (f t))
    (hnonneg : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 ≤ f t z)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (g : Phase → E) :
    Integrable g (vlasovMeasure f t) ↔
      Integrable (fun z => f t z • g z) (volume : Measure Phase) := by
  unfold vlasovMeasure
  rw [integrable_withDensity_iff_integrable_smul'
    (mix_vlasov_density_measurable hcont ht)
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
  have e : (fun z => (ENNReal.ofReal (f t z)).toReal • g z) =
      fun z => f t z • g z :=
    funext fun z => by rw [ENNReal.toReal_ofReal (hnonneg t ht z)]
  rw [e]

end RieszChaos.ProofsB
