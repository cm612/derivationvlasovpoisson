module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Function

/-- A fixed-offset shell probability of order `r³` gives the first moment
of the integrated multiplier. The finite law may be restricted to the
good set, and the radius and exponent are absorbed in the two coefficients. -/
theorem cut_repeat_shell_mean_conditional {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {h B p : ℝ} (hh : 0 ≤ h)
    (hB : 0 ≤ B) (hp : 0 ≤ p) {F : ℝ → Ω → ℝ} (V : ℝ → Set Ω)
    (hV : ∀ u ∈ Ioc 0 h, MeasurableSet (V u))
    (hF : Integrable (uncurry F) ((volume.restrict (Ioc 0 h)).prod μ))
    (hprob : ∀ u ∈ Ioc 0 h, μ.real (V u) ≤ p)
    (hpt : ∀ u ∈ Ioc 0 h, ∀ᵐ ω ∂μ, 0 ≤ F u ω ∧ F u ω ≤ (V u).indicator (fun _ => B) ω) :
    ∫ ω, (∫ u in (0 : ℝ)..h, F u ω) ∂μ ≤ h * B * p := by
  rw [show (fun ω => ∫ u in (0 : ℝ)..h, F u ω) =
      (fun ω => ∫ u in Ioc 0 h, F u ω) from
        funext fun ω => intervalIntegral.integral_of_le hh]
  rw [← integral_integral_swap hF]
  have hrow (u : ℝ) (hu : u ∈ Ioc 0 h) : ∫ ω, F u ω ∂μ ≤ B * p := by
    have hi : Integrable ((V u).indicator (fun _ : Ω => B)) μ :=
      (integrable_const B).indicator (hV u hu)
    calc
      _ ≤ ∫ ω, (V u).indicator (fun _ : Ω => B) ω ∂μ :=
        integral_mono_of_nonneg ((hpt u hu).mono fun _ h => h.1) hi
          ((hpt u hu).mono fun _ h => h.2)
      _ = μ.real (V u) * B := by rw [integral_indicator_const _ (hV u hu), smul_eq_mul]
      _ ≤ B * p := by rw [mul_comm B p]; exact mul_le_mul_of_nonneg_right (hprob u hu) hB
  calc
    _ ≤ ∫ _u in Ioc (0 : ℝ) h, B * p :=
      setIntegral_mono_on hF.integral_prod_left integrableOn_const measurableSet_Ioc hrow
    _ = _ := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc, sub_zero, max_eq_left hh]
      ring

end RieszChaos.ProofsB
