module
public import RepulsiveChaos.Restart.Rest.Remaining.Kernel

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- (IP3-9a) Good/bad split of a time integral (abstract real analysis, no estimate): let `g = gfar + gnear` on `Icc a b`, all three integrable on `Icc a b`, `Bd` measurable with `volume (Bd ∩ Icc a b) ≤ ofReal ε`,
`|gfar u| ≤ F` for `u ∉ Bd`, `|gfar u| ≤ Cr` for all `u` (crude bound).  Then `|∫_{Icc a b} g| ≤ (b - a) F + ε Cr + ∫_{Icc a b} |gnear|`.
Route: `∫ g = ∫ gfar + ∫ gnear` (`integral_add`, `setIntegral_congr_fun`), `|∫ gnear| ≤ ∫ |gnear|` (`abs_integral_le_integral_abs`), `∫ gfar = ∫_{Icc \\ Bd} gfar + ∫_{Icc ∩ Bd} gfar` (`integral_add_compl`-type split of the set), the first `≤ F (b-a)`, the second `≤ Cr * ε`.
The last term is the ABSOLUTE near integrand: IP3-6 bounds `∑ |centredScore|` pair by pair, which is how it is proved.  [~30 lines] -/
theorem slice_good_bad (a b : ℝ) (hab : a ≤ b) (g gfar gnear : ℝ → ℝ) (hsum : ∀ u ∈ Icc a b, g u = gfar u + gnear u)
    (hg : IntegrableOn g (Icc a b)) (hfar : IntegrableOn gfar (Icc a b)) (hnear : IntegrableOn gnear (Icc a b))
    (Bd : Set ℝ) (hBd : MeasurableSet Bd) (ε : ℝ) (hε : volume (Bd ∩ Icc a b) ≤ ENNReal.ofReal ε) (F Cr : ℝ) (hF : 0 ≤ F) (hCr : 0 ≤ Cr)
    (hε0 : 0 ≤ ε) (hgood : ∀ u ∈ Icc a b, u ∉ Bd → |gfar u| ≤ F) (hcrude : ∀ u ∈ Icc a b, |gfar u| ≤ Cr) :
    |∫ u in Icc a b, g u| ≤ (b-a)*F + ε*Cr + ∫ u in Icc a b, |gnear u| := by
  have hI : MeasurableSet (Icc a b) := measurableSet_Icc
  have hsplit : ∫ u in Icc a b, g u = (∫ u in Icc a b, gfar u) + (∫ u in Icc a b, gnear u) := by
    rw [← integral_add hfar hnear]
    exact setIntegral_congr_fun hI (fun u hu => hsum u hu)
  have hnear' : |∫ u in Icc a b, gnear u| ≤ ∫ u in Icc a b, |gnear u| := abs_integral_le_integral_abs
  have hfin : volume (Icc a b) < ⊤ := measure_Icc_lt_top
  have hdec : (∫ u in Bd ∩ Icc a b, gfar u) + (∫ u in Icc a b \ Bd, gfar u) = ∫ u in Icc a b, gfar u := by
    rw [inter_comm]
    exact integral_inter_add_sdiff hBd hfar
  have hgoodpart : |∫ u in Icc a b \ Bd, gfar u| ≤ F * (b-a) := by
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc a b \ Bd) (f := gfar) (C := F)
      (lt_of_le_of_lt (measure_mono sdiff_subset) hfin)
      (fun u hu => by rw [Real.norm_eq_abs]; exact hgood u hu.1 hu.2)
    have hr : volume.real (Icc a b \ Bd) ≤ b - a := by
      rw [← Real.volume_real_Icc_of_le hab]
      exact measureReal_mono sdiff_subset
    rw [Real.norm_eq_abs] at h
    calc |∫ u in Icc a b \ Bd, gfar u| ≤ F * volume.real (Icc a b \ Bd) := h
      _ ≤ F * (b-a) := mul_le_mul_of_nonneg_left hr hF
  have hbadpart : |∫ u in Bd ∩ Icc a b, gfar u| ≤ Cr * ε := by
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Bd ∩ Icc a b) (f := gfar) (C := Cr)
      (lt_of_le_of_lt hε (ENNReal.ofReal_lt_top))
      (fun u hu => by rw [Real.norm_eq_abs]; exact hcrude u hu.2)
    have hvr : volume.real (Bd ∩ Icc a b) ≤ ε := by
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal hε0 hε
    rw [Real.norm_eq_abs] at h
    calc |∫ u in Bd ∩ Icc a b, gfar u| ≤ Cr * volume.real (Bd ∩ Icc a b) := h
      _ ≤ Cr * ε := mul_le_mul_of_nonneg_left hvr hCr
  have hfarI : |∫ u in Icc a b, gfar u| ≤ (b-a)*F + ε*Cr := by
    rw [← hdec]
    have h1 := abs_add_le (∫ u in Bd ∩ Icc a b, gfar u) (∫ u in Icc a b \ Bd, gfar u)
    linarith [hbadpart, hgoodpart, h1]
  rw [hsplit]
  linarith [abs_add_le (∫ u in Icc a b, gfar u) (∫ u in Icc a b, gnear u), hfarI, hnear']

end RepulsiveChaos.RestartRest
