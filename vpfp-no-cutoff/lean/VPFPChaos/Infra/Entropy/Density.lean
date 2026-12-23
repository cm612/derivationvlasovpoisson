module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Relative entropy of an exponential tilt

If `Q = P.withDensity (ofReal (exp (-Λ)))` with `P, Q` probability measures and `Λ` measurable and
`P`-integrable, then `KL(P | Q) = ofReal (∫ Λ dP)` (`klDiv_withDensity_exp_neg`), and for a
measurable `Y`, `KL(P.map Y | Q.map Y) ≤ ofReal (∫ Λ dP)` (`klDiv_map_withDensity_exp_neg_le`),
by data processing.
-/

@[expose] public section

namespace VPFPChaos

open MeasureTheory InformationTheory Real
open scoped ENNReal

/-- **Relative entropy of an exponential tilt.** -/
theorem klDiv_withDensity_exp_neg {α : Type*} [MeasurableSpace α] {P Q : Measure α}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {Λ : α → ℝ} (hΛ : Measurable Λ)
    (hint : Integrable Λ P) (hQ : Q = P.withDensity (fun x => ENNReal.ofReal (Real.exp (-Λ x)))) :
    klDiv P Q = ENNReal.ofReal (∫ x, Λ x ∂P) := by
  set g : α → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-Λ x)) with hg
  set f : α → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (Λ x)) with hf
  have hgm : Measurable g := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hΛ.neg)
  have hfm : Measurable f := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hΛ)
  -- `P` is the tilt of `Q` by `exp Λ`
  have hPeq : Q.withDensity f = P := by
    rw [hQ, ← withDensity_mul P hgm hfm]
    have h1 : g * f = fun _ => (1 : ℝ≥0∞) := by
      funext x
      simp only [Pi.mul_apply, hg, hf]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      simp
    rw [h1]
    exact withDensity_one
  have hac : P ≪ Q := by
    rw [← hPeq]
    exact withDensity_absolutelyContinuous Q f
  -- the log-likelihood ratio of `P` against `Q` is `Λ`, `P`-a.e.
  have hrn : (Q.withDensity f).rnDeriv Q =ᵐ[Q] f := Measure.rnDeriv_withDensity Q hfm
  rw [hPeq] at hrn
  have hllr : llr P Q =ᵐ[P] fun x => Λ x := by
    have h2 := hac.ae_le hrn
    filter_upwards [h2] with x hx
    rw [llr, hx, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  have hint' : Integrable (llr P Q) P := hint.congr hllr.symm
  rw [klDiv_of_ac_of_integrable hac hint', integral_congr_ae hllr]
  simp

/-- **Data processing for the exponential tilt.** For a measurable `Y`,
`KL(P.map Y | Q.map Y) ≤ ofReal (∫ Λ dP)`. -/
theorem klDiv_map_withDensity_exp_neg_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {Λ : α → ℝ}
    (hΛ : Measurable Λ) (hint : Integrable Λ P)
    (hQ : Q = P.withDensity (fun x => ENNReal.ofReal (Real.exp (-Λ x))))
    {Y : α → β} (hY : Measurable Y) :
    klDiv (P.map Y) (Q.map Y) ≤ ENNReal.ofReal (∫ x, Λ x ∂P) := by
  rw [← klDiv_withDensity_exp_neg hΛ hint hQ]
  exact klDiv_map_le P Q hY

end VPFPChaos
