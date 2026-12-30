module

public import RieszChaos.ProofsB.ShlVisitDuration

/-!
# Interval integral of a visit-type bound (input to M1 sup, TeX eq:shell)

If `|f u| ≤ c1 + c2 · 1_J(u)` on `(0,h]` with `J = [u0 - 6r/b, u0 + 6r/b]`, then
`|∫_0^h f| ≤ c1 + c2 · (12 r / b)` (for `0 ≤ h ≤ 1`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

theorem shl_visit_integral (f : ℝ → ℝ) {h r c1 c2 b u0 : ℝ}
    (hh : 0 ≤ h) (hh1 : h ≤ 1) (hr : 0 ≤ r) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hb : 0 ≤ b)
    (hF : ∀ u ∈ Ioc (0 : ℝ) h,
      |f u| ≤ c1 + c2 * (Icc (u0 - 6 * r / b) (u0 + 6 * r / b)).indicator (fun _ => (1 : ℝ)) u) :
    |∫ u in (0 : ℝ)..h, f u| ≤ c1 + c2 * (12 * r / b) := by
  set J := Icc (u0 - 6 * r / b) (u0 + 6 * r / b) with hJ
  have hJmeas : MeasurableSet J := measurableSet_Icc
  have hind : IntervalIntegrable (J.indicator (fun _ => (1 : ℝ))) volume 0 h := by
    apply IntegrableOn.intervalIntegrable
    exact (integrableOn_const (by simp)).indicator hJmeas
  have hgint : IntervalIntegrable (fun u : ℝ => c1 + c2 * J.indicator (fun _ => (1 : ℝ)) u)
      volume 0 h :=
    intervalIntegrable_const.add (hind.const_mul c2)
  have hbound := intervalIntegral.norm_integral_le_of_norm_le (f := f) hh
    (Eventually.of_forall (fun u hu => by simpa [Real.norm_eq_abs] using hF u hu)) hgint
  have hcalc : ∫ u in (0 : ℝ)..h, (c1 + c2 * J.indicator (fun _ => (1 : ℝ)) u) =
      c1 * h + c2 * volume.real (Ioc (0 : ℝ) h ∩ J) := by
    rw [intervalIntegral.integral_of_le hh, integral_add, integral_const_mul,
      integral_indicator hJmeas]
    · simp only [setIntegral_const, smul_eq_mul, mul_one]
      have h1 : volume.real (Ioc (0 : ℝ) h) = h := by
        rw [Real.volume_real_Ioc]; simp [hh]
      have h2 : (volume.restrict (Ioc (0 : ℝ) h)).real J = volume.real (Ioc (0 : ℝ) h ∩ J) :=
        by rw [measureReal_restrict_apply hJmeas, inter_comm]
      rw [h1, h2]
      ring
    · exact integrableOn_const (by simp)
    · exact (integrableOn_const (by simp)).indicator hJmeas |>.const_mul c2
  have hvolJ : volume.real J = 12 * r / b := by
    rw [hJ, Real.volume_real_Icc]
    have hw : (0 : ℝ) ≤ (u0 + 6 * r / b) - (u0 - 6 * r / b) := by
      have : 0 ≤ 6 * r / b := div_nonneg (by positivity) hb
      linarith
    rw [max_eq_left hw]
    ring
  have hvolS : volume.real (Ioc (0 : ℝ) h ∩ J) ≤ 12 * r / b := by
    rw [← hvolJ]
    exact measureReal_mono inter_subset_right (by simp [hJ])
  rw [Real.norm_eq_abs, hcalc] at hbound
  have hfin : c1 * h + c2 * volume.real (Ioc (0 : ℝ) h ∩ J) ≤ c1 + c2 * (12 * r / b) := by
    have : c1 * h ≤ c1 := by nlinarith
    nlinarith
  linarith

end RieszChaos.ProofsB
