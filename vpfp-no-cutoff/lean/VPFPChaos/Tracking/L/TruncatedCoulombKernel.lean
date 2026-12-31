module
public import VPFPChaos.Tracking.L.KernelMoments
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Normed.Module.Convex

/-!
# Block L: truncated Coulomb potentials under uniformly bounded densities

This file isolates the deterministic analytic core of the time-zero continuity of the
reference field.  For a fixed `x`, the kernel `y ↦ kC (x - y)` is continuous away from `x`
and its singularity at `x` is mild enough to be controlled by a uniform bound on the
densities of the measures involved.  Splitting the kernel into a bounded continuous
truncated part and a small-ball remainder gives convergence of the full Coulomb integral
from convergence of the truncated integrals.  The local ball estimate is uniform in the
measure and in `x`.
-/

@[expose] public section

namespace VPFPChaos.Tracking

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

/-- A continuous cutoff in `[0,1]`, equal to `0` on `[0, r/2]` and to `1` on `[r, ∞)`. -/
noncomputable def trkL_spatialCutoff (r t : ℝ) : ℝ :=
  max 0 (min 1 (2 * t / r - 1))

/-- The spatial cutoff is continuous. -/
theorem trkL_spatialCutoff_continuous (r : ℝ) : Continuous (trkL_spatialCutoff r) := by
  unfold trkL_spatialCutoff
  fun_prop

/-- The spatial cutoff takes values in `[0,1]`. -/
theorem trkL_spatialCutoff_bounds (r t : ℝ) :
    0 ≤ trkL_spatialCutoff r t ∧ trkL_spatialCutoff r t ≤ 1 := by
  unfold trkL_spatialCutoff
  constructor
  · exact le_max_left _ _
  · exact max_le zero_le_one (min_le_left _ _)

/-- The spatial cutoff vanishes when `t ≤ r/2`. -/
theorem trkL_spatialCutoff_eq_zero {r t : ℝ} (hr : 0 < r) (ht : t ≤ r / 2) :
    trkL_spatialCutoff r t = 0 := by
  unfold trkL_spatialCutoff
  have hle : 2 * t / r - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_one hr]
    linarith
  rw [min_eq_right (show 2 * t / r - 1 ≤ 1 by linarith), max_eq_left hle]

/-- The spatial cutoff equals `1` when `r ≤ t`. -/
theorem trkL_spatialCutoff_eq_one {r t : ℝ} (hr : 0 < r) (ht : r ≤ t) :
    trkL_spatialCutoff r t = 1 := by
  unfold trkL_spatialCutoff
  have hge : 1 ≤ 2 * t / r - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hr]
    linarith
  rw [min_eq_left hge, max_eq_right zero_le_one]

/-- The kernel multiplied by the spatial cutoff at scale `r`. -/
noncomputable def trkL_cutoffKernel (x : Pos) (r : ℝ) (y : Pos) : Pos :=
  trkL_spatialCutoff r ‖x - y‖ • kC (x - y)

/-- The truncated kernel is continuous in `y` for `r > 0`. -/
theorem trkL_cutoffKernel_continuous {x : Pos} {r : ℝ} (hr : 0 < r) :
    Continuous (fun y : Pos => trkL_cutoffKernel x r y) := by
  rw [continuous_iff_continuousAt]
  intro y0
  by_cases hnear : ‖x - y0‖ < r / 2
  · have hball : {y : Pos | ‖x - y‖ < r / 2} ∈ 𝓝 y0 := by
      have hcont : Continuous fun y : Pos => ‖x - y‖ :=
        continuous_norm.comp (continuous_const.sub continuous_id)
      exact hcont.continuousAt.preimage_mem_nhds (Iio_mem_nhds hnear)
    have heq : (fun _ : Pos => (0 : Pos)) =ᶠ[𝓝 y0] fun y : Pos => trkL_cutoffKernel x r y := by
      filter_upwards [hball] with y hy
      unfold trkL_cutoffKernel
      rw [trkL_spatialCutoff_eq_zero hr hy.le, zero_smul]
    exact continuousAt_const.congr heq
  · have hpos : 0 < ‖x - y0‖ := by
      have hge : r / 2 ≤ ‖x - y0‖ := le_of_not_gt hnear
      linarith
    have hne : x - y0 ≠ 0 := norm_pos_iff.mp hpos
    unfold trkL_cutoffKernel
    have hkc : ContinuousAt (fun y : Pos => kC (x - y)) y0 := by
      have hsub : Continuous fun y : Pos => x - y := continuous_const.sub continuous_id
      exact ContinuousAt.comp (f := fun y : Pos => x - y) (g := kC)
        (trkL_kC_continuousAt hne) (hsub.continuousAt)
    have hcut : ContinuousAt (fun y : Pos => trkL_spatialCutoff r ‖x - y‖) y0 := by
      have hnorm : Continuous fun y : Pos => ‖x - y‖ :=
        continuous_norm.comp (continuous_const.sub continuous_id)
      exact (trkL_spatialCutoff_continuous r).continuousAt.comp hnorm.continuousAt
    exact hcut.smul hkc

/-- The truncated kernel is bounded by `|x - y|⁻²`. -/
theorem trkL_cutoffKernel_norm_le (x : Pos) (r : ℝ) (y : Pos) :
    ‖trkL_cutoffKernel x r y‖ ≤ ‖kC (x - y)‖ := by
  unfold trkL_cutoffKernel
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (trkL_spatialCutoff_bounds r ‖x - y‖).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (trkL_spatialCutoff_bounds r ‖x - y‖).2

/-- The truncated kernel is bounded by `4 / r²` for `r > 0`. -/
theorem trkL_cutoffKernel_norm_le_const {x : Pos} {r : ℝ} (hr : 0 < r) (y : Pos) :
    ‖trkL_cutoffKernel x r y‖ ≤ 4 / r ^ 2 := by
  unfold trkL_cutoffKernel
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (trkL_spatialCutoff_bounds r ‖x - y‖).1]
  by_cases hzero : trkL_spatialCutoff r ‖x - y‖ = 0
  · rw [hzero, zero_mul]
    positivity
  · have hgt : r / 2 < ‖x - y‖ := by
      by_contra hle
      exact hzero (trkL_spatialCutoff_eq_zero hr (le_of_not_gt hle))
    have hcutle := (trkL_spatialCutoff_bounds r ‖x - y‖).2
    have hkc : ‖kC (x - y)‖ = (‖x - y‖ ^ 2)⁻¹ := trkL_kC_norm_all _
    have hnormpos : 0 < ‖x - y‖ := by linarith
    have hsq : (r / 2) ^ 2 ≤ ‖x - y‖ ^ 2 := by
      have hnonneg : 0 ≤ r / 2 := (half_pos hr).le
      nlinarith [norm_nonneg (x - y)]
    calc trkL_spatialCutoff r ‖x - y‖ * ‖kC (x - y)‖
        ≤ 1 * ‖kC (x - y)‖ := by
          exact mul_le_mul_of_nonneg_right hcutle (norm_nonneg _)
      _ = (‖x - y‖ ^ 2)⁻¹ := by rw [one_mul, hkc]
      _ ≤ ((r / 2) ^ 2)⁻¹ := by
          have h := one_div_le_one_div_of_le (a := (r / 2) ^ 2) (b := ‖x - y‖ ^ 2)
            (by positivity) hsq
          simpa [one_div] using h
      _ = 4 / r ^ 2 := by
          field_simp [hr.ne']
          ring

/-- The complement of the cutoff is supported in the ball of radius `r`. -/
theorem trkL_kC_sub_cutoffKernel_eq_zero {x : Pos} {r : ℝ} (hr : 0 < r) {y : Pos}
    (hy : y ∉ Metric.closedBall x r) :
    kC (x - y) - trkL_cutoffKernel x r y = 0 := by
  have hlt : r < ‖x - y‖ := by
    have hdist : r < dist y x := by
      simpa [Metric.mem_closedBall] using hy
    simpa [dist_eq_norm, norm_sub_rev] using hdist
  unfold trkL_cutoffKernel
  have hone : trkL_spatialCutoff r ‖x - y‖ = 1 :=
    trkL_spatialCutoff_eq_one hr hlt.le
  rw [hone, one_smul, sub_self]

/-- The complement of the cutoff has norm bounded by `‖kC (x - y)‖`. -/
theorem trkL_kC_sub_cutoffKernel_norm_le (x : Pos) (r : ℝ) (y : Pos) :
    ‖kC (x - y) - trkL_cutoffKernel x r y‖ ≤ ‖kC (x - y)‖ := by
  unfold trkL_cutoffKernel
  have hc0 := (trkL_spatialCutoff_bounds r ‖x - y‖).1
  have hc1 := (trkL_spatialCutoff_bounds r ‖x - y‖).2
  have hsub : kC (x - y) - trkL_spatialCutoff r ‖x - y‖ • kC (x - y)
      = (1 - trkL_spatialCutoff r ‖x - y‖) • kC (x - y) := by
    rw [sub_smul, one_smul]
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)



/-- A measure on `Pos` has density bounded by `M` if it is the Lebesgue measure weighted by a
measurable real density taking values in `[0, M]`. -/
def trkL_densityBoundedBy (M : ℝ) (μ : Measure Pos) : Prop :=
  ∃ ρ : Pos → ℝ, Measurable ρ ∧ (∀ x, 0 ≤ ρ x ∧ ρ x ≤ M) ∧
    μ = volume.withDensity (fun x => ENNReal.ofReal (ρ x))

/-- **Uniform small-ball kernel bound.** For a measure with density at most `M`, the integral
of `‖kC (x - y)‖` over the ball of radius `r` around `x` is at most `M · 8π r`, uniformly in
`x` and in the measure. -/
theorem trkL_withDensity_kernel_ball_le
    {ρ : Pos → ℝ} (hρmeas : Measurable ρ)
    {M : ℝ} (hM : 0 ≤ M) (hρle : ∀ y, ρ y ≤ M)
    (x : Pos) {r : ℝ} (hr0 : 0 < r) :
    ∫⁻ y in Metric.closedBall x r, ENNReal.ofReal ‖kC (x - y)‖
        ∂(volume.withDensity (fun y => ENNReal.ofReal (ρ y)))
      ≤ ENNReal.ofReal (M * (8 * Real.pi * r)) := by
  set B : Set Pos := Metric.closedBall x r with hB
  have hBmeas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hdens_meas : Measurable (fun y : Pos => ENNReal.ofReal (ρ y)) :=
    ENNReal.measurable_ofReal.comp hρmeas
  have hk_meas : Measurable fun y : Pos => kC (x - y) :=
    trkL_kC_measurable.comp (measurable_const.sub measurable_id)
  have hg_meas : Measurable (fun y : Pos => ENNReal.ofReal ‖kC (x - y)‖) :=
    ENNReal.measurable_ofReal.comp (continuous_norm.measurable.comp hk_meas)
  have hmul_meas : Measurable fun y : Pos =>
      ENNReal.ofReal M * ENNReal.ofReal ‖kC (x - y)‖ :=
    measurable_const.mul hg_meas
  calc ∫⁻ y in B, ENNReal.ofReal ‖kC (x - y)‖
        ∂(volume.withDensity (fun y => ENNReal.ofReal (ρ y)))
      = ∫⁻ y in B, ENNReal.ofReal (ρ y) * ENNReal.ofReal ‖kC (x - y)‖
          ∂(volume : Measure Pos) := by
        rw [setLIntegral_withDensity_eq_setLIntegral_mul volume hdens_meas hg_meas hBmeas]
        rfl
    _ ≤ ∫⁻ y in B, ENNReal.ofReal M * ENNReal.ofReal ‖kC (x - y)‖
          ∂(volume : Measure Pos) := by
        refine setLIntegral_mono hmul_meas fun y _ => ?_
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hρle y)) _
    _ = ENNReal.ofReal M *
          ∫⁻ y in B, ENNReal.ofReal ‖kC (x - y)‖ ∂(volume : Measure Pos) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal M *
          ∫⁻ z in Metric.closedBall (0 : Pos) r,
            ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) ∂(volume : Measure Pos) := by
        rw [trkL_kernel_ball_eq]
    _ ≤ ENNReal.ofReal M * ENNReal.ofReal (8 * Real.pi * r) := by
        gcongr
        exact trkL_lintegral_norm_inv_sq_ball r hr0
    _ = ENNReal.ofReal (M * (8 * Real.pi * r)) := by
        rw [← ENNReal.ofReal_mul hM]

/-- `kC (x - ·)` is integrable against any finite measure with a density bounded by `M`. -/
theorem trkL_kernel_integrable_of_density
    {ρ : Pos → ℝ} (hρmeas : Measurable ρ)
    {M : ℝ} (hM : 0 ≤ M) (hρle : ∀ y, ρ y ≤ M)
    (hfin : IsFiniteMeasure (volume.withDensity (fun y => ENNReal.ofReal (ρ y))))
    (x : Pos) :
    Integrable (fun y : Pos => kC (x - y))
      (volume.withDensity (fun y => ENNReal.ofReal (ρ y))) := by
  letI : IsFiniteMeasure (volume.withDensity (fun y => ENNReal.ofReal (ρ y))) := hfin
  set μ : Measure Pos := volume.withDensity (fun y => ENNReal.ofReal (ρ y)) with hμ
  have hmeas_fun : Measurable fun y : Pos => kC (x - y) :=
    trkL_kC_measurable.comp (measurable_const.sub measurable_id)
  refine ⟨hmeas_fun.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  set B : Set Pos := Metric.closedBall x (1 : ℝ) with hB
  have hBmeas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  rw [← lintegral_add_compl (fun y : Pos => ENNReal.ofReal ‖kC (x - y)‖) hBmeas]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · have hball := trkL_withDensity_kernel_ball_le (ρ := ρ) hρmeas hM hρle x zero_lt_one
    exact lt_of_le_of_lt hball ENNReal.ofReal_lt_top
  · have hcomp_meas : MeasurableSet Bᶜ := hBmeas.compl
    have hpt : ∀ y ∈ Bᶜ, ENNReal.ofReal ‖kC (x - y)‖ ≤ ENNReal.ofReal (1 : ℝ) := by
      intro y hy
      have hgt : 1 < ‖x - y‖ := by
        have hd : 1 < dist y x := by
          simpa [hB, Metric.mem_closedBall] using hy
        simpa [dist_eq_norm, norm_sub_rev] using hd
      rw [trkL_kC_norm_all]
      apply ENNReal.ofReal_le_ofReal
      have hsq : (1 : ℝ) ≤ ‖x - y‖ ^ 2 := by
        nlinarith [norm_nonneg (x - y)]
      have h := one_div_le_one_div_of_le (a := (1 : ℝ)) (b := ‖x - y‖ ^ 2)
        one_pos hsq
      simpa [one_div] using h
    have hle : ∫⁻ y in Bᶜ, ENNReal.ofReal ‖kC (x - y)‖ ∂μ
        ≤ ENNReal.ofReal (1 : ℝ) * μ Bᶜ := by
      calc ∫⁻ y in Bᶜ, ENNReal.ofReal ‖kC (x - y)‖ ∂μ
          ≤ ∫⁻ y in Bᶜ, ENNReal.ofReal (1 : ℝ) ∂μ :=
            setLIntegral_mono measurable_const hpt
        _ = ENNReal.ofReal (1 : ℝ) * μ Bᶜ := setLIntegral_const _ _
    refine lt_of_le_of_lt hle ?_
    refine ENNReal.mul_lt_top ?_ ?_
    · simp
    · exact lt_top_iff_ne_top.mpr (measure_ne_top μ Bᶜ)

/-- **Small-ball remainder bound.** For a measure with density at most `M`, the integral of
the complement of the truncated kernel has norm at most `M · 8π r`. -/
theorem trkL_kC_sub_cutoffKernel_integral_norm_le
    {ρ : Pos → ℝ} (hρmeas : Measurable ρ)
    {M : ℝ} (hM : 0 ≤ M) (hρle : ∀ y, ρ y ≤ M)
    (x : Pos) {r : ℝ} (hr0 : 0 < r) :
    ‖∫ y : Pos, (kC (x - y) - trkL_cutoffKernel x r y)
        ∂(volume.withDensity (fun y => ENNReal.ofReal (ρ y)))‖
      ≤ M * (8 * Real.pi * r) := by
  set μ : Measure Pos := volume.withDensity (fun y => ENNReal.ofReal (ρ y)) with hμ
  set B : Set Pos := Metric.closedBall x r with hB
  have hBmeas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hk_meas : Measurable fun y : Pos => kC (x - y) :=
    trkL_kC_measurable.comp (measurable_const.sub measurable_id)
  have hcut_meas : Measurable fun y : Pos => trkL_cutoffKernel x r y :=
    (trkL_cutoffKernel_continuous hr0).measurable
  have hrem_meas : Measurable fun y : Pos =>
      ‖kC (x - y) - trkL_cutoffKernel x r y‖ :=
    continuous_norm.measurable.comp (hk_meas.sub hcut_meas)
  have hk_norm_meas : Measurable fun y : Pos => ENNReal.ofReal ‖kC (x - y)‖ :=
    ENNReal.measurable_ofReal.comp (continuous_norm.measurable.comp hk_meas)
  have hset : (∫ y in B, (kC (x - y) - trkL_cutoffKernel x r y) ∂μ)
      = ∫ y, (kC (x - y) - trkL_cutoffKernel x r y) ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := B) (μ := μ) (f := fun y : Pos => kC (x - y) - trkL_cutoffKernel x r y)
      (fun y hy => trkL_kC_sub_cutoffKernel_eq_zero hr0 hy)
  rw [← hset]
  have hball := trkL_withDensity_kernel_ball_le (ρ := ρ) hρmeas hM hρle x hr0
  have hfin_ball : (∫⁻ y in B, ENNReal.ofReal ‖kC (x - y)‖ ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hball
  calc ‖∫ y in B, (kC (x - y) - trkL_cutoffKernel x r y) ∂μ‖
      ≤ ∫ y in B, ‖kC (x - y) - trkL_cutoffKernel x r y‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ = ENNReal.toReal
          (∫⁻ y in B, ENNReal.ofReal ‖kC (x - y) - trkL_cutoffKernel x r y‖ ∂μ) := by
        exact integral_eq_lintegral_of_nonneg_ae
          (μ := μ.restrict B)
          (f := fun y : Pos => ‖kC (x - y) - trkL_cutoffKernel x r y‖)
          (Filter.Eventually.of_forall fun y => norm_nonneg _)
          hrem_meas.aestronglyMeasurable
    _ ≤ ENNReal.toReal
          (∫⁻ y in B, ENNReal.ofReal ‖kC (x - y)‖ ∂μ) := by
        refine ENNReal.toReal_mono hfin_ball ?_
        exact setLIntegral_mono hk_norm_meas fun y _ =>
          ENNReal.ofReal_le_ofReal (trkL_kC_sub_cutoffKernel_norm_le x r y)
    _ ≤ ENNReal.toReal (ENNReal.ofReal (M * (8 * Real.pi * r))) :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hball
    _ = M * (8 * Real.pi * r) := by
        rw [ENNReal.toReal_ofReal]
        positivity

end VPFPChaos.Tracking
