module

public import RieszChaos.Setting.Linearised
public import RieszChaos.Setting.C2Profile

/-!
# Two-derivative versions of the probability-measure facts of `Setting/Linearised`

The frozen lemmas `isProbabilityMeasure_vlasovMeasure_zero` and
`BaseProfile.isProbabilityMeasure_vlasovMeasure` are stated for `BaseProfile`.
Their proofs use only positivity, the classical solution's integrability and
the initial mass, all of which `C2Profile` provides.
-/

@[expose] public section

open MeasureTheory

namespace RieszChaos

/-- Under `C2Profile`, the initial measure `f_0 dz` is a probability measure. -/
theorem C2Profile.isProbabilityMeasure_vlasovMeasure_zero {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : C2Profile α T f) : IsProbabilityMeasure (vlasovMeasure f 0) := by
  constructor
  rw [vlasovMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := by
    unfold profileTimeInterval
    exact ⟨le_rfl, by linarith [h.hT]⟩
  have hint : Integrable (f 0) (volume : Measure Phase) := h.classical.integrable 0 h0
  have hnn : 0 ≤ᵐ[volume] f 0 := by
    filter_upwards with z
    exact le_of_lt (h.positive 0 h0 z)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, h.initial_mass_one]
  simp

/-- Under `C2Profile`, every time-`t` density measure `f_t dz` along the Vlasov
frame is a probability measure. -/
theorem C2Profile.isProbabilityMeasure_vlasovMeasure {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : C2Profile α T f) {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    IsProbabilityMeasure (vlasovMeasure f t) :=
  hframe.isProbabilityMeasure_vlasovMeasure (C2Profile.isProbabilityMeasure_vlasovMeasure_zero h) ht

end RieszChaos
