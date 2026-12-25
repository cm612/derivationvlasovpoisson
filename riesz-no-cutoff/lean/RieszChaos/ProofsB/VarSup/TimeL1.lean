module

public import RieszChaos.Proofs.Dyson
public import RieszChaos.Information.PosteriorMeasure

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped ENNReal

/-- An (L^1) bound on a time derivative controls the (L^1) increment. -/
theorem varSup_time_L1 {X : Type} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (F G : ℝ → X → ℝ) {s t : ℝ} (hst : s ≤ t) (hm : Measurable (Function.uncurry G))
    (hd : ∀ᵐ x ∂μ, (∀ r ∈ Set.Icc s t, HasDerivAt (fun u => F u x) (G r x) r) ∧
      ContinuousOn (fun u => G u x) (Set.Icc s t))
    {C : ℝ≥0∞} (hb : ∀ r ∈ Set.Icc s t, (∫⁻ x, ‖G r x‖ₑ ∂μ) ≤ C) :
    (∫⁻ x, ‖F t x - F s x‖ₑ ∂μ) ≤ ENNReal.ofReal (t-s)*C := by
  let ν := (volume : Measure ℝ).restrict (Ioc s t)
  have hinc : ∀ᵐ x ∂μ, ‖F t x - F s x‖ₑ ≤ ∫⁻ r, ‖G r x‖ₑ ∂ν := by
    filter_upwards [hd] with x hx
    have hcont : ContinuousOn (fun u => G u x) (uIcc s t) := by rw [uIcc_of_le hst]; exact hx.2
    have hi : (∫ r in s..t, G r x) = F t x - F s x :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r hr => hx.1 r (by rwa [uIcc_of_le hst] at hr)) hcont.intervalIntegrable
    rw [← hi, intervalIntegral.integral_of_le hst]
    exact eNorm_integral_le_lintegral_eNorm _
  have hmeas : Measurable (fun p : X × ℝ => ‖G p.2 p.1‖ₑ) :=
    (hm.comp measurable_swap).eNorm
  calc
    _ ≤ ∫⁻ x, ∫⁻ r, ‖G r x‖ₑ ∂ν ∂μ := lintegral_mono_ae hinc
    _ = ∫⁻ r, ∫⁻ x, ‖G r x‖ₑ ∂μ ∂ν :=
      lintegral_lintegral_swap hmeas.aemeasurable
    _ ≤ ∫⁻ _ : ℝ, C ∂ν :=
      lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono
        (fun r hr => hb r ⟨hr.1.le, hr.2⟩))
    _ = _ := by rw [lintegral_const, mul_comm]; simp [ν, Real.volume_Ioc]

end RieszChaos.ProofsB
