module

public import VPFPChaos.Tracking.Interface.A3
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A3 support: polar coordinates on `ℝ³`

A general polar-coordinate formula for `lintegral`s on `Pos = ℝ³`, obtained from
Mathlib's `homeomorphUnitSphereProd`.  It is used to prove the ball Poincaré estimate
behind the maximal-gradient oscillation inequality of block A3.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A3

open CoulombCutoff MeasureTheory Set Metric
open scoped NNReal ENNReal Pointwise Topology

/-- The measure `volumeIoiPow 2` on `(0,∞)` (density `r²` for Lebesgue measure) converted
to an integral over `ℝ` on `Ioi 0`. -/
lemma trkA3_lintegral_volumeIoiPow_two {g : Ioi (0 : ℝ) → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ r : Ioi (0 : ℝ), g r ∂(Measure.volumeIoiPow 2)) =
      ∫⁻ r in Ioi (0 : ℝ),
        (if hr : 0 < r then g ⟨r, hr⟩ * ENNReal.ofReal (r ^ 2) else 0) := by
  have hdens : Measurable (fun r : Ioi (0 : ℝ) => ENNReal.ofReal ((r : ℝ) ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((measurable_subtypeVal).pow_const 2)
  unfold Measure.volumeIoiPow
  rw [lintegral_withDensity_eq_lintegral_mul
    (μ := (volume : Measure ℝ).comap Subtype.val) hdens hg]
  have hcongr : (∫⁻ a : Ioi (0 : ℝ),
        ((fun r : Ioi (0 : ℝ) => ENNReal.ofReal ((r : ℝ) ^ 2)) * g) a
          ∂((volume : Measure ℝ).comap Subtype.val)) =
      ∫⁻ a : Ioi (0 : ℝ),
        (if hr : 0 < (a : ℝ) then g ⟨a, hr⟩ * ENNReal.ofReal ((a : ℝ) ^ 2) else 0)
          ∂((volume : Measure ℝ).comap Subtype.val) := by
    refine lintegral_congr fun a => ?_
    simp only [Pi.mul_apply]
    have ha0 : (0 : ℝ) < (a : ℝ) := a.property
    rw [dif_pos ha0]
    exact mul_comm _ _
  rw [hcongr]
  rw [lintegral_subtype_comap (μ := (volume : Measure ℝ))
    (s := Ioi (0 : ℝ)) measurableSet_Ioi
    (f := fun r : ℝ => if hr : 0 < r then g ⟨r, hr⟩ * ENNReal.ofReal (r ^ 2) else 0)]

/-- General polar-coordinate formula for `lintegral`s on `ℝ³`. -/
theorem trkA3_polar_lintegral {f : Pos → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x : Pos, f x ∂(volume : Measure Pos)) =
      ∫⁻ ω : sphere (0 : Pos) 1,
        ∫⁻ r in Ioi (0 : ℝ), f (r • (ω : Pos)) * ENNReal.ofReal (r ^ 2)
          ∂(volume : Measure ℝ) ∂((volume : Measure Pos).toSphere) := by
  have hcompl : (∫⁻ x : Pos, f x ∂(volume : Measure Pos)) =
      ∫⁻ x : ({0}ᶜ : Set Pos), f (x : Pos)
        ∂(Measure.comap Subtype.val (volume : Measure Pos)) := by
    rw [lintegral_subtype_comap (μ := (volume : Measure Pos))
      (s := ({0}ᶜ : Set Pos)) (measurableSet_singleton (0 : Pos)).compl f]
    rw [← lintegral_add_compl (μ := (volume : Measure Pos)) f
      (measurableSet_singleton (0 : Pos))]
    have hzero : (∫⁻ x in ({0} : Set Pos), f x ∂(volume : Measure Pos)) = 0 :=
      setLIntegral_measure_zero (μ := (volume : Measure Pos)) {0} f (measure_singleton (0 : Pos))
    rw [hzero, zero_add]
  rw [hcompl]
  let G : sphere (0 : Pos) 1 × Ioi (0 : ℝ) → ℝ≥0∞ :=
    fun p => f (p.2.val • (p.1 : Pos))
  have hGmeas : Measurable G := by
    have hsmul : Measurable (fun p : sphere (0 : Pos) 1 × Ioi (0 : ℝ) =>
        p.2.val • (p.1 : Pos)) := by
      change Measurable (fun p : sphere (0 : Pos) 1 × Ioi (0 : ℝ) =>
        (p.2 : ℝ) • (p.1 : Pos))
      exact (measurable_subtypeVal.comp measurable_snd).smul
        (measurable_subtypeVal.comp measurable_fst)
    exact hf.comp hsmul
  have hmp := (volume : Measure Pos).measurePreserving_homeomorphUnitSphereProd
  have hcomp := hmp.lintegral_comp hGmeas
  have hLHS : (∫⁻ a : ({0}ᶜ : Set Pos), G (homeomorphUnitSphereProd Pos a)
        ∂(Measure.comap Subtype.val (volume : Measure Pos))) =
      ∫⁻ a : ({0}ᶜ : Set Pos), f (a : Pos)
        ∂(Measure.comap Subtype.val (volume : Measure Pos)) := by
    refine lintegral_congr fun a => ?_
    have hsymm := homeomorphUnitSphereProd_symm_apply_coe (E := Pos)
      (homeomorphUnitSphereProd Pos a)
    have ha : ((homeomorphUnitSphereProd Pos).symm (homeomorphUnitSphereProd Pos a) : Pos) =
        (a : Pos) := by
      rw [Homeomorph.symm_apply_apply]
    simp only [G]
    rw [← ha, hsymm]
  have hfr : Module.finrank ℝ Pos - 1 = 2 := by
    have h : Module.finrank ℝ Pos = 3 := by simp
    rw [h]
  rw [← hLHS, hcomp]
  rw [hfr]
  rw [lintegral_prod G hGmeas.aemeasurable]
  refine lintegral_congr fun ω => ?_
  have hωmeas : Measurable (fun r : Ioi (0 : ℝ) =>
      f ((r : ℝ) • (ω : Pos))) :=
    hf.comp ((measurable_subtypeVal).smul measurable_const)
  change (∫⁻ r : Ioi (0 : ℝ), f ((r : ℝ) • (ω : Pos))
      ∂(Measure.volumeIoiPow 2)) = _
  rw [trkA3_lintegral_volumeIoiPow_two hωmeas]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr0 : (0 : ℝ) < r := hr
  rw [dif_pos hr0]

end VPFPChaos.Tracking.A3
