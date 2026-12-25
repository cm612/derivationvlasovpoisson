module

public import RieszChaos.ProofsB.Dense.DiagonalSevenPower

/-! # Move the retained pair to the first time in the diagonal square -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set
open scoped ENNReal

/-- Restriction to a retained initial group can be enlarged to any common
forward envelope at the first time. The product density costs only
the square of the one-particle bound. -/
theorem dense_diagonal_pair_transport_of_preserving {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    {s F : ℝ} (hF : 0≤F)
    (H : MeasurePreserving (Φ s 0) (vlasovMeasure f 0) (vlasovMeasure f s))
    [SFinite (vlasovMeasure f 0)] [SFinite (vlasovMeasure f s)]
    {U V : Set (Phase×Phase)} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hsub : ∀ p∈U,(Φ s 0 p.1,Φ s 0 p.2)∈V)
    (hf : Measurable (f s))
    (hfBound : ∀ p∈V, f s p.1 ≤ F ∧ f s p.2 ≤ F)
    {G : Phase × Phase → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ p in U,G (Φ s 0 p.1,Φ s 0 p.2) ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))) ≤
      ENNReal.ofReal (F^2)*(∫⁻ p in V,G p ∂(volume : Measure (Phase×Phase))) := by
  have hp := H.prod H
  calc
    _ ≤ ∫⁻ p in (Prod.map (Φ s 0) (Φ s 0)) ⁻¹' V,
      G (Φ s 0 p.1,Φ s 0 p.2) ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) :=
      lintegral_mono_set hsub
    _ = ∫⁻ p in V,G p ∂((vlasovMeasure f s).prod (vlasovMeasure f s)) :=
      hp.setLIntegral_comp_preimage hV hG
    _ ≤ _ := by
      unfold vlasovMeasure
      have hfm : Measurable (fun z : Phase=>ENNReal.ofReal (f s z)) :=
        ENNReal.measurable_ofReal.comp hf
      rw [prod_withDensity hfm hfm,← Measure.volume_eq_prod]
      conv_lhs => rw [← lintegral_indicator hV]
      rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop : Measurable (fun p : Phase×Phase =>
        ENNReal.ofReal (f s p.1)*ENNReal.ofReal (f s p.2))) (hG.indicator hV)]
      calc
        _ ≤ ∫⁻ p : Phase×Phase, ENNReal.ofReal (F^2)*(V.indicator G p) := by
          apply lintegral_mono
          intro p
          change (ENNReal.ofReal (f s p.1)*ENNReal.ofReal (f s p.2))*(V.indicator G p) ≤ ENNReal.ofReal (F^2)*(V.indicator G p)
          by_cases h : p∈V
          · rw [indicator_of_mem h]
            apply mul_le_mul' _ le_rfl
            have hp := hfBound p h
            rw [pow_two,ENNReal.ofReal_mul hF]
            exact mul_le_mul' (ENNReal.ofReal_le_ofReal hp.1) (ENNReal.ofReal_le_ofReal hp.2)
          · rw [indicator_of_notMem h,mul_zero,mul_zero]
        _ = _ := by rw [lintegral_const_mul _ (hG.indicator hV),lintegral_indicator hV]

theorem dense_diagonal_pair_transport {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (H : IsVlasovFrame α T f Φ)
    {s F : ℝ} (hs : s∈profileTimeInterval T) (hF : 0≤F)
    [SFinite (vlasovMeasure f 0)] [SFinite (vlasovMeasure f s)]
    {U V : Set (Phase×Phase)} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hsub : ∀ p∈U,(Φ s 0 p.1,Φ s 0 p.2)∈V)
    (hf : Measurable (f s))
    (hfBound : ∀ p∈V, f s p.1 ≤ F ∧ f s p.2 ≤ F)
    {G : Phase × Phase → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ p in U,G (Φ s 0 p.1,Φ s 0 p.2) ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))) ≤
      ENNReal.ofReal (F^2)*(∫⁻ p in V,G p ∂(volume : Measure (Phase×Phase))) := by
  exact dense_diagonal_pair_transport_of_preserving hF (H.pushes_measure s hs)
    hU hV hsub hf hfBound hG

end RieszChaos.ProofsB
