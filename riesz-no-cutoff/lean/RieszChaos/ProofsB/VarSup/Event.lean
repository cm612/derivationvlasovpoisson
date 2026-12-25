module

public import RieszChaos.Information.PosteriorMeasure

/-! # From affinity to the probability of a likelihood event -/

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped ENNReal

private theorem varSup_event_pointwise {r u : ℝ} (hr : 0 ≤ r) (hlog : Real.log r ≤ u) :
    r ≤ Real.exp (u/2) * Real.sqrt r := by
  rcases eq_or_lt_of_le hr with hzero | hpos
  · simp [← hzero]
  have hsq : Real.exp (u/2)^2 = Real.exp u := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hroot : Real.sqrt r ≤ Real.exp (u/2) := by
    rw [Real.sqrt_le_left (Real.exp_pos _).le, hsq]
    exact (Real.log_le_iff_le_exp hpos).mp hlog
  calc
    r = Real.sqrt r * Real.sqrt r := (Real.mul_self_sqrt hr).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg _)

/-- An affinity bound on the probability that the log likelihood is at most `u`. -/
theorem varSup_event {X : Type} [MeasurableSpace X] (F Q : Measure X)
    [IsProbabilityMeasure F] [IsProbabilityMeasure Q] (hac : F ≪ Q) (u : ℝ) :
    F.real {x | Real.log ((F.rnDeriv Q x).toReal) ≤ u} ≤
      Real.exp (u/2) * (measureAffinity F Q).toReal := by
  let r := F.rnDeriv Q
  let E := {x | Real.log ((r x).toReal) ≤ u}
  let H (x : X) := ENNReal.ofReal (Real.sqrt ((r x).toReal))
  have hr : Measurable r := Measure.measurable_rnDeriv _ _
  have hE : MeasurableSet E :=
    measurableSet_le ((ENNReal.measurable_toReal.comp hr).log) measurable_const
  have hr_top : ∀ᵐ x ∂Q, r x ≠ ⊤ :=
    (Measure.rnDeriv_lt_top F Q).mono fun _ h => h.ne
  have hH : Measurable H :=
    ENNReal.measurable_ofReal.comp ((ENNReal.measurable_toReal.comp hr).sqrt)
  have hF : Q.withDensity r = F := Measure.withDensity_rnDeriv_eq F Q hac
  have haff : measureAffinity F Q = ∫⁻ x, H x ∂Q := by
    have h := measureAffinity_withDensity Q hr
      (measurable_const : Measurable (fun _ : X => (1:ℝ≥0∞))) hr_top
      (Filter.Eventually.of_forall fun _ => ENNReal.one_ne_top)
    have hQ : Q.withDensity (fun _ : X => (1:ℝ≥0∞)) = Q := withDensity_one
    simpa only [hF, hQ, ENNReal.toReal_one, mul_one] using h
  have hbound : F E ≤ ENNReal.ofReal (Real.exp (u/2)) * measureAffinity F Q := by
    calc
      F E = ∫⁻ x in E, r x ∂Q := by
        calc
          F E = (Q.withDensity r) E := by rw [hF]
          _ = _ := withDensity_apply _ hE
      _ ≤ ∫⁻ x in E, ENNReal.ofReal (Real.exp (u/2)) * H x ∂Q := by
        apply setLIntegral_mono_ae (measurable_const.mul hH).aemeasurable
        filter_upwards [hr_top] with x hx hmem
        change r x ≤ ENNReal.ofReal (Real.exp (u/2)) * ENNReal.ofReal (Real.sqrt ((r x).toReal))
        calc
          r x = ENNReal.ofReal ((r x).toReal) := (ENNReal.ofReal_toReal hx).symm
          _ ≤ ENNReal.ofReal (Real.exp (u/2) * Real.sqrt ((r x).toReal)) :=
            ENNReal.ofReal_le_ofReal (varSup_event_pointwise ENNReal.toReal_nonneg hmem)
          _ = _ := ENNReal.ofReal_mul (Real.exp_pos _).le
      _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (u/2)) * H x ∂Q :=
        by simpa only [Measure.restrict_univ] using
          lintegral_mono_set (μ := Q) (f := fun x => ENNReal.ofReal (Real.exp (u/2)) * H x)
            (subset_univ E)
      _ = _ := by rw [lintegral_const_mul _ hH, haff]
  have hfin : measureAffinity F Q < ⊤ := (measureAffinity_le_one (μ := F) (ν := Q)).trans_lt ENNReal.one_lt_top
  have hrhs := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := Real.exp (u/2))) hfin
  have hreal := ENNReal.toReal_mono hrhs.ne hbound
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hreal
  exact hreal

end RieszChaos.ProofsB
