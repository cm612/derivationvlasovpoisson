module

public import VPFPChaos.Tracking.L.Basic
public import VPFPChaos.Tracking.X2.OmegaTail
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Block L: the spatial density of the initial law

This file represents the position marginal of `initialMeasure fIn` as a Lebesgue density
`trkL_spatialDensity fIn x = ∫⁻ v, ofReal (fIn (x, v)) ∂volume`, and proves the bound
`ρ(x) ≤ C₀ (∫ exp(-κ |v|²)) (1 + |x|²)^{-m/2}` following from the `IsData` bound.
The consequences are the ball upper bounds used in the close-pair tag argument of
`VPFP-tracking.tex` lines 807--824.
-/

@[expose] public section

namespace VPFPChaos.Tracking

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.X2

/-- The spatial density of `initialMeasure fIn`:
`ρ(x) = ∫ f_in(x, v) dv`. -/
noncomputable def trkL_spatialDensity (fIn : Phase → ℝ) (x : Pos) : ℝ≥0∞ :=
  ∫⁻ v : Pos, ENNReal.ofReal (fIn (x, v)) ∂(volume : Measure Pos)

/-- The position marginal of `initialMeasure fIn`. -/
noncomputable def trkL_spatialMeasure (fIn : Phase → ℝ) : Measure Pos :=
  (initialMeasure fIn).map Prod.fst

/-- The position marginal is the measure with density `trkL_spatialDensity fIn`. -/
theorem trkL_spatialMeasure_eq_withDensity {fIn : Phase → ℝ} (hfm : Measurable fIn) :
    trkL_spatialMeasure fIn = volume.withDensity (trkL_spatialDensity fIn) := by
  classical
  ext s hs
  rw [trkL_spatialMeasure, Measure.map_apply measurable_fst hs, initialMeasure,
    withDensity_apply _ (measurable_fst hs), withDensity_apply _ hs]
  set g : Phase → ℝ≥0∞ := fun z => ENNReal.ofReal (fIn z) with hg
  have hgm : AEMeasurable g (volume : Measure Phase) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hfm.aemeasurable
  have hprod : (volume : Measure Phase) = (volume : Measure Pos).prod (volume : Measure Pos) :=
    Measure.volume_eq_prod Pos Pos
  have h1 : ∫⁻ z in Prod.fst ⁻¹' s, g z ∂(volume : Measure Phase)
      = ∫⁻ z : Phase, (Prod.fst ⁻¹' s).indicator g z ∂(volume : Measure Phase) := by
    rw [lintegral_indicator (measurable_fst hs)]
  rw [h1]
  have hind : (Prod.fst ⁻¹' s).indicator g =
      fun z : Phase => s.indicator (fun x : Pos => g (x, z.2)) z.1 := by
    funext z
    by_cases hz : z.1 ∈ s <;> simp [Set.indicator, hz]
  rw [hind]
  have hmeas_ind : AEMeasurable
      (fun z : Phase => s.indicator (fun x : Pos => g (x, z.2)) z.1)
      ((volume : Measure Pos).prod (volume : Measure Pos)) := by
    have hm1 : AEMeasurable g ((volume : Measure Pos).prod (volume : Measure Pos)) := by
      rw [← Measure.volume_eq_prod Pos Pos]
      exact hgm
    have hm2 : MeasurableSet (Prod.fst ⁻¹' s : Set Phase) := measurable_fst hs
    have hind2 : AEMeasurable ((Prod.fst ⁻¹' s : Set Phase).indicator g)
        ((volume : Measure Pos).prod (volume : Measure Pos)) := hm1.indicator hm2
    convert hind2 using 1
    funext z
    by_cases hz : z.1 ∈ s <;> simp [Set.indicator, hz]
  rw [hprod, lintegral_prod _ hmeas_ind]
  have hinner : ∀ x : Pos,
      ∫⁻ v : Pos, s.indicator (fun x' : Pos => g (x', v)) x ∂(volume : Measure Pos)
        = s.indicator (fun x' : Pos => ∫⁻ v : Pos, g (x', v) ∂(volume : Measure Pos)) x := by
    intro x
    by_cases hx : x ∈ s
    · simp [Set.indicator, hx]
    · simp [Set.indicator, hx]
  simp_rw [hinner]
  rw [lintegral_indicator hs]
  rfl

/-- The constant `C₀ ∫ exp(-κ |v|²) dv` bounding the spatial density. -/
noncomputable def trkL_spatialConst (C₀ κ : ℝ) : ℝ := C₀ * trkX2_velInt κ

/-- Under the `IsData` bound, the spatial density is at most
`C₀ (∫ exp(-κ |v|²)) (1 + |x|²)^{-m/2}`. -/
theorem trkL_spatialDensity_le {C₀ m κ : ℝ} (hC₀ : 0 < C₀) (hκ : 0 < κ)
    {fIn : Phase → ℝ}
    (hbound : ∀ z : Phase,
      fIn z ≤ C₀ * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖z.2‖ ^ 2)))
    (x : Pos) :
    trkL_spatialDensity fIn x
      ≤ ENNReal.ofReal (trkL_spatialConst C₀ κ * (1 + ‖x‖ ^ 2) ^ (-(m / 2))) := by
  unfold trkL_spatialDensity
  set A : ℝ≥0∞ := ENNReal.ofReal (C₀ * (1 + ‖x‖ ^ 2) ^ (-(m / 2))) with hA
  set E : Pos → ℝ≥0∞ := fun v => ENNReal.ofReal (Real.exp (-(κ * ‖v‖ ^ 2))) with hE
  have hmajor : ∀ v : Pos, ENNReal.ofReal (fIn (x, v)) ≤ A * E v := by
    intro v
    have hle := hbound (x, v)
    have hpos0 : 0 ≤ C₀ * (1 + ‖x‖ ^ 2) ^ (-(m / 2)) := by positivity
    calc ENNReal.ofReal (fIn (x, v))
        ≤ ENNReal.ofReal (C₀ * (1 + ‖x‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖v‖ ^ 2))) :=
          ENNReal.ofReal_le_ofReal hle
      _ = ENNReal.ofReal (C₀ * (1 + ‖x‖ ^ 2) ^ (-(m / 2))) *
            ENNReal.ofReal (Real.exp (-(κ * ‖v‖ ^ 2))) := ENNReal.ofReal_mul hpos0
  calc ∫⁻ v : Pos, ENNReal.ofReal (fIn (x, v)) ∂(volume : Measure Pos)
      ≤ ∫⁻ v : Pos, A * E v ∂(volume : Measure Pos) := lintegral_mono hmajor
    _ = A * ∫⁻ v : Pos, E v ∂(volume : Measure Pos) := by
        rw [lintegral_const_mul'']
        exact (ENNReal.measurable_ofReal.comp (by fun_prop : Measurable fun v : Pos =>
          Real.exp (-(κ * ‖v‖ ^ 2)))).aemeasurable
    _ = A * ENNReal.ofReal (trkX2_velInt κ) := by rw [trkX2_velInt_eq_lintegral κ hκ]
    _ = ENNReal.ofReal (trkL_spatialConst C₀ κ * (1 + ‖x‖ ^ 2) ^ (-(m / 2))) := by
        rw [hA, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        unfold trkL_spatialConst
        ring

/-- The position marginal is a probability measure under `IsData`. -/
theorem trkL_spatialMeasure_isProbability {T C₀ m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hdata : IsData T C₀ m κ ν fIn W E γ) :
    IsProbabilityMeasure (trkL_spatialMeasure fIn) := by
  haveI hμ : IsProbabilityMeasure (initialMeasure fIn) :=
    trkL_initialMeasure_isProbabilityMeasure hdata.measurable hdata.nonneg hdata.mass
  constructor
  rw [trkL_spatialMeasure, Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
  exact measure_univ

/-- The probability that an initial position lies in a closed ball, under `IsData`. -/
theorem trkL_spatialMeasure_ball_le {T C₀ m κ ν : ℝ} (hT : 0 < T) (hC₀ : 0 < C₀)
    (hm : 3 < m) (hκ : 0 < κ) {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hdata : IsData T C₀ m κ ν fIn W E γ) (x : Pos) {r : ℝ} (hr : 0 ≤ r) :
    trkL_spatialMeasure fIn (Metric.closedBall x r)
      ≤ ENNReal.ofReal (trkL_spatialConst C₀ κ * (4 * Real.pi / 3) * r ^ 3) := by
  rw [trkL_spatialMeasure_eq_withDensity hdata.measurable,
    withDensity_apply _ (Metric.isClosed_closedBall.measurableSet)]
  have hbound := trkL_spatialDensity_le hC₀ hκ hdata.bound
  have hvolc : (volume : Measure Pos) (Metric.closedBall x r)
      = ENNReal.ofReal (4 * Real.pi / 3 * r ^ 3) := by
    rw [EuclideanSpace.volume_closedBall_fin_three]
    rw [← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hbound_on : ∀ y ∈ Metric.closedBall x r,
      trkL_spatialDensity fIn y
        ≤ ENNReal.ofReal (trkL_spatialConst C₀ κ) := by
    intro y hy
    refine (hbound y).trans ?_
    have hpoly : (1 + ‖y‖ ^ 2) ^ (-(m / 2)) ≤ 1 := trkX2_poly_le_one m (by linarith) y
    apply ENNReal.ofReal_le_ofReal
    have hC1 : 0 ≤ trkL_spatialConst C₀ κ := by
      unfold trkL_spatialConst
      have hv := trkX2_velInt_nonneg κ
      positivity
    simpa using mul_le_mul_of_nonneg_left hpoly hC1
  have hs : MeasurableSet (Metric.closedBall x r : Set Pos) :=
    Metric.isClosed_closedBall.measurableSet
  calc ∫⁻ y in Metric.closedBall x r, trkL_spatialDensity fIn y ∂(volume : Measure Pos)
      ≤ ∫⁻ _y in Metric.closedBall x r, ENNReal.ofReal (trkL_spatialConst C₀ κ)
          ∂(volume : Measure Pos) := by
        rw [← lintegral_indicator hs, ← lintegral_indicator hs]
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ Metric.closedBall x r
        · simp only [Set.indicator_of_mem hy]
          exact hbound_on y hy
        · simp [Set.indicator, hy]
    _ = ENNReal.ofReal (trkL_spatialConst C₀ κ) *
          (volume : Measure Pos) (Metric.closedBall x r) := by
        rw [lintegral_const, Measure.restrict_apply_univ]
    _ = ENNReal.ofReal (trkL_spatialConst C₀ κ * (4 * Real.pi / 3) * r ^ 3) := by
        rw [hvolc]
        have hnn : 0 ≤ trkL_spatialConst C₀ κ := by
          unfold trkL_spatialConst
          have hv := trkX2_velInt_nonneg κ
          positivity
        rw [← ENNReal.ofReal_mul hnn]
        congr 1; ring

end VPFPChaos.Tracking
