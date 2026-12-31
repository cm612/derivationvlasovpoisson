module

public import RieszChaos.ProofsB.SignCore.Sgt4B3

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

/-- The positive part of an interval integral of a nonnegative function. -/
theorem sgt4b_interval_le (a b : ℝ) (hab : a ≤ b) (M : ℝ → ℝ) (hM : ∀ u, 0 ≤ M u) :
    ENNReal.ofReal (∫ u in a..b, M u) ≤ ∫⁻ u in Ioc a b, ENNReal.ofReal (M u) := by
  rw [intervalIntegral.integral_of_le hab]
  by_cases hint : IntegrableOn M (Ioc a b)
  · rw [ofReal_integral_eq_lintegral_ofReal hint]
    exact ae_of_all _ (fun u => hM u)
  · rw [integral_undef hint, ENNReal.ofReal_zero]
    exact zero_le

/-- One averaged link term is bounded by the lintegral of the majorant. -/
theorem sgt4b_avg_le (c h : ℝ) (hc : 0 ≤ c) (hh : 0 ≤ h) (M g : ℝ → ℝ)
    (hM0 : ∀ u, 0 ≤ M u) (hMg : ∀ u, M u ≤ g u) :
    ENNReal.ofReal (c * (∫ u in (0 : ℝ)..h, M u)) ≤
      ENNReal.ofReal c * ∫⁻ u in Ioc 0 h, ENNReal.ofReal (g u) := by
  rw [ENNReal.ofReal_mul hc]
  gcongr
  refine (sgt4b_interval_le 0 h hh M hM0).trans ?_
  exact lintegral_mono (fun u => ENNReal.ofReal_le_ofReal (hMg u))

/-- The three link terms `H + H'/D + D H` are bounded by `ofReal (3 D c)` times the majorant. -/
theorem sgt4b_chain {c D h : ℝ} (hc : 0 ≤ c) (hD : 1 ≤ D) (hh : 0 ≤ h)
    (Mb Mb' g : ℝ → ℝ) (hM0 : ∀ u, 0 ≤ Mb u) (hM0' : ∀ u, 0 ≤ Mb' u)
    (hMb : ∀ u, Mb u ≤ g u) (hMb' : ∀ u, Mb' u ≤ g u) :
    ENNReal.ofReal (c * (∫ u in (0 : ℝ)..h, Mb u) + (c * (∫ u in (0 : ℝ)..h, Mb' u)) / D +
        D * (c * (∫ u in (0 : ℝ)..h, Mb u))) ≤
      ENNReal.ofReal (3 * D * c) * ∫⁻ u in Ioc 0 h, ENNReal.ofReal (g u) := by
  have hD0 : 0 ≤ D := by linarith
  have hIb : 0 ≤ ∫ u in (0 : ℝ)..h, Mb u := intervalIntegral.integral_nonneg hh (fun u _ => hM0 u)
  have hIb' : 0 ≤ ∫ u in (0 : ℝ)..h, Mb' u :=
    intervalIntegral.integral_nonneg hh (fun u _ => hM0' u)
  have hHb : 0 ≤ c * (∫ u in (0 : ℝ)..h, Mb u) := mul_nonneg hc hIb
  have hHb' : 0 ≤ c * (∫ u in (0 : ℝ)..h, Mb' u) := mul_nonneg hc hIb'
  have hq : (c * (∫ u in (0 : ℝ)..h, Mb' u)) / D ≤ c * (∫ u in (0 : ℝ)..h, Mb' u) :=
    div_le_self hHb' hD
  have h1 : ENNReal.ofReal (c * (∫ u in (0 : ℝ)..h, Mb u) + (c * (∫ u in (0 : ℝ)..h, Mb' u)) / D +
        D * (c * (∫ u in (0 : ℝ)..h, Mb u))) ≤
      ENNReal.ofReal (c * (∫ u in (0 : ℝ)..h, Mb u)) +
        ENNReal.ofReal (c * (∫ u in (0 : ℝ)..h, Mb' u)) +
        ENNReal.ofReal D * ENNReal.ofReal (c * (∫ u in (0 : ℝ)..h, Mb u)) := by
    have e1 := ENNReal.ofReal_add_le (p := c * (∫ u in (0 : ℝ)..h, Mb u) +
        (c * (∫ u in (0 : ℝ)..h, Mb' u)) / D) (q := D * (c * (∫ u in (0 : ℝ)..h, Mb u)))
    have e2 := ENNReal.ofReal_add_le (p := c * (∫ u in (0 : ℝ)..h, Mb u))
        (q := (c * (∫ u in (0 : ℝ)..h, Mb' u)) / D)
    have e3 : ENNReal.ofReal ((c * (∫ u in (0 : ℝ)..h, Mb' u)) / D) ≤
        ENNReal.ofReal (c * (∫ u in (0 : ℝ)..h, Mb' u)) := ENNReal.ofReal_le_ofReal hq
    have e4 : ENNReal.ofReal (D * (c * (∫ u in (0 : ℝ)..h, Mb u))) =
        ENNReal.ofReal D * ENNReal.ofReal (c * (∫ u in (0 : ℝ)..h, Mb u)) :=
      ENNReal.ofReal_mul hD0
    calc _ ≤ _ := e1
      _ ≤ ENNReal.ofReal (c * (∫ u in (0 : ℝ)..h, Mb u)) +
          ENNReal.ofReal ((c * (∫ u in (0 : ℝ)..h, Mb' u)) / D) +
          ENNReal.ofReal (D * (c * (∫ u in (0 : ℝ)..h, Mb u))) := by gcongr
      _ ≤ _ := by rw [e4] at *; gcongr
  have hq1 : ENNReal.ofReal (c * (∫ u in (0 : ℝ)..h, Mb u)) ≤
      ENNReal.ofReal c * ∫⁻ u in Ioc 0 h, ENNReal.ofReal (g u) :=
    sgt4b_avg_le c h hc hh Mb g hM0 hMb
  have hq2 : ENNReal.ofReal (c * (∫ u in (0 : ℝ)..h, Mb' u)) ≤
      ENNReal.ofReal c * ∫⁻ u in Ioc 0 h, ENNReal.ofReal (g u) :=
    sgt4b_avg_le c h hc hh Mb' g hM0' hMb'
  have hcoef : (2 : ℝ≥0∞) + ENNReal.ofReal D ≤ ENNReal.ofReal (3 * D) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_add (by norm_num) hD0]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hfac : ENNReal.ofReal (3 * D * c) = ENNReal.ofReal (3 * D) * ENNReal.ofReal c :=
    ENNReal.ofReal_mul (by linarith)
  rw [hfac]
  calc _ ≤ ENNReal.ofReal (c * (∫ u in (0 : ℝ)..h, Mb u)) +
          ENNReal.ofReal (c * (∫ u in (0 : ℝ)..h, Mb' u)) +
          ENNReal.ofReal D * ENNReal.ofReal (c * (∫ u in (0 : ℝ)..h, Mb u)) := h1
    _ ≤ (ENNReal.ofReal c * ∫⁻ u in Ioc 0 h, ENNReal.ofReal (g u)) +
          (ENNReal.ofReal c * ∫⁻ u in Ioc 0 h, ENNReal.ofReal (g u)) +
          ENNReal.ofReal D * (ENNReal.ofReal c * ∫⁻ u in Ioc 0 h, ENNReal.ofReal (g u)) := by
        gcongr
    _ = (2 + ENNReal.ofReal D) * (ENNReal.ofReal c * ∫⁻ u in Ioc 0 h, ENNReal.ofReal (g u)) := by
        ring
    _ ≤ ENNReal.ofReal (3 * D) * (ENNReal.ofReal c * ∫⁻ u in Ioc 0 h, ENNReal.ofReal (g u)) := by
        gcongr
    _ = ENNReal.ofReal (3 * D) * ENNReal.ofReal c * ∫⁻ u in Ioc 0 h, ENNReal.ofReal (g u) := by
        ring

end RieszChaos.ProofsB
