module

public import VPFPChaos.Tracking.L.Kernel
public import VPFPChaos.Tracking.L.TailCube
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Block L: kernel moment bounds

This file proves the radial bounds for `|z|⁻⁴` outside the unit ball and on
annuli in `ℝ³`, using the unit-ball estimate from `Kernel`.
-/

@[expose] public section

namespace VPFPChaos.Tracking

open CoulombCutoff MeasureTheory Set Filter Topology
open VPFPChaos.Tracking.X2
open scoped NNReal ENNReal Pointwise

/-- Radial bound at radius one: `∫_{|z| ≤ 1} |z|⁻² dz ≤ 8π`. -/
theorem trkL_lintegral_norm_inv_sq_unitBall :
    ∫⁻ z : Pos in Metric.closedBall (0 : Pos) 1, ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) ∂volume
      ≤ ENNReal.ofReal (8 * Real.pi) := by
  simpa using trkL_lintegral_norm_inv_sq_ball 1 zero_lt_one

/-- Pointwise comparison outside the unit ball: `|z|⁻⁴ ≤ 4 (1+|z|²)⁻²`. -/
lemma trkL_norm_inv_four_le_profile {z : Pos} (hz : 1 ≤ ‖z‖) :
    (‖z‖ ^ 4)⁻¹ ≤ 4 * (1 + ‖z‖ ^ 2) ^ (-(4 / 2 : ℝ)) := by
  have hprof : (1 + ‖z‖ ^ 2) ^ (-(4 / 2 : ℝ)) = ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ := by
    rw [show -(4 / 2 : ℝ) = -(2 : ℝ) by norm_num,
      Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + ‖z‖ ^ 2)]
    rw [Real.rpow_two]
  have hsq : (1 + ‖z‖ ^ 2) ^ 2 ≤ 4 * ‖z‖ ^ 4 := by
    have hle : 1 + ‖z‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 := by
      have hz2 : 1 ≤ ‖z‖ ^ 2 := by nlinarith [hz, sq_nonneg ‖z‖, hz]
      linarith
    have hpos : 0 ≤ 1 + ‖z‖ ^ 2 := by positivity
    calc (1 + ‖z‖ ^ 2) ^ 2 ≤ (2 * ‖z‖ ^ 2) ^ 2 := by nlinarith [hpos, hle]
      _ = 4 * (‖z‖ ^ 2) ^ 2 := by ring
      _ = 4 * ‖z‖ ^ 4 := by ring
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one hz
  have h1 : (‖z‖ ^ 4)⁻¹ = 4 * (4 * ‖z‖ ^ 4)⁻¹ := by
    field_simp [pow_ne_zero 4 hzpos.ne']
  have hinv : (4 * ‖z‖ ^ 4)⁻¹ ≤ ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ :=
    inv_anti₀ (by positivity : 0 < (1 + ‖z‖ ^ 2) ^ 2) hsq
  rw [hprof]
  calc (‖z‖ ^ 4)⁻¹ = 4 * (4 * ‖z‖ ^ 4)⁻¹ := h1
    _ ≤ 4 * ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ := by gcongr

/-- Outside the unit ball, `∫_{|z|>1} |z|⁻⁴ dz ≤ 4 ∫ (1+|z|²)⁻² dz = 4 trkX2_posInt 4`. -/
theorem trkL_lintegral_norm_inv_four_outside :
    ∫⁻ z : Pos in (Metric.closedBall (0 : Pos) 1)ᶜ,
        ENNReal.ofReal ((‖z‖ ^ 4)⁻¹) ∂volume
      ≤ ENNReal.ofReal (4 * trkX2_posInt 4) := by
  have hcompl_meas : MeasurableSet ((Metric.closedBall (0 : Pos) 1)ᶜ) :=
    Metric.isClosed_closedBall.measurableSet.compl
  have hstep : ∫⁻ z : Pos in (Metric.closedBall (0 : Pos) 1)ᶜ,
        ENNReal.ofReal ((‖z‖ ^ 4)⁻¹) ∂volume
      ≤ ∫⁻ z : Pos in (Metric.closedBall (0 : Pos) 1)ᶜ,
          ENNReal.ofReal (4 * (1 + ‖z‖ ^ 2) ^ (-(4 / 2 : ℝ))) ∂volume := by
    refine lintegral_mono_ae ?_
    filter_upwards [MeasureTheory.ae_restrict_mem hcompl_meas] with z hz
    have hz1 : 1 ≤ ‖z‖ := by
      have hlt : 1 < ‖z‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hz
      exact hlt.le
    exact ENNReal.ofReal_le_ofReal (trkL_norm_inv_four_le_profile hz1)
  have hconst : ∫⁻ z : Pos in (Metric.closedBall (0 : Pos) 1)ᶜ,
          ENNReal.ofReal (4 * (1 + ‖z‖ ^ 2) ^ (-(4 / 2 : ℝ))) ∂volume
        ≤ ENNReal.ofReal 4 *
            ∫⁻ z : Pos, ENNReal.ofReal ((1 + ‖z‖ ^ 2) ^ (-(4 / 2 : ℝ))) ∂volume := by
    have hcongr : ∫⁻ z : Pos in (Metric.closedBall (0 : Pos) 1)ᶜ,
          ENNReal.ofReal (4 * (1 + ‖z‖ ^ 2) ^ (-(4 / 2 : ℝ))) ∂volume
        = ∫⁻ z : Pos in (Metric.closedBall (0 : Pos) 1)ᶜ,
            ENNReal.ofReal 4 * ENNReal.ofReal ((1 + ‖z‖ ^ 2) ^ (-(4 / 2 : ℝ))) ∂volume := by
      apply lintegral_congr
      intro z
      exact ENNReal.ofReal_mul (by positivity)
    rw [hcongr]
    calc ∫⁻ z : Pos in (Metric.closedBall (0 : Pos) 1)ᶜ,
            ENNReal.ofReal 4 * ENNReal.ofReal ((1 + ‖z‖ ^ 2) ^ (-(4 / 2 : ℝ))) ∂volume
        ≤ ∫⁻ z : Pos in Set.univ, ENNReal.ofReal 4 *
            ENNReal.ofReal ((1 + ‖z‖ ^ 2) ^ (-(4 / 2 : ℝ))) ∂volume :=
          lintegral_mono_set (μ := (volume : Measure Pos))
            (s := (Metric.closedBall (0 : Pos) 1)ᶜ) (t := Set.univ)
            (f := fun z : Pos => ENNReal.ofReal 4 *
              ENNReal.ofReal ((1 + ‖z‖ ^ 2) ^ (-(4 / 2 : ℝ))))
            (fun _ _ => Set.mem_univ _)
      _ = ∫⁻ z : Pos, ENNReal.ofReal 4 *
            ENNReal.ofReal ((1 + ‖z‖ ^ 2) ^ (-(4 / 2 : ℝ))) ∂volume := by
          rw [Measure.restrict_univ]
      _ = ENNReal.ofReal 4 *
            ∫⁻ z : Pos, ENNReal.ofReal ((1 + ‖z‖ ^ 2) ^ (-(4 / 2 : ℝ))) ∂volume := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hprofint : ∫⁻ z : Pos, ENNReal.ofReal ((1 + ‖z‖ ^ 2) ^ (-(4 / 2 : ℝ))) ∂volume
      = ENNReal.ofReal (trkX2_posInt 4) := trkX2_posInt_eq_lintegral 4 (by norm_num)
  calc ∫⁻ z : Pos in (Metric.closedBall (0 : Pos) 1)ᶜ,
        ENNReal.ofReal ((‖z‖ ^ 4)⁻¹) ∂volume
      ≤ ∫⁻ z : Pos in (Metric.closedBall (0 : Pos) 1)ᶜ,
          ENNReal.ofReal (4 * (1 + ‖z‖ ^ 2) ^ (-(4 / 2 : ℝ))) ∂volume := hstep
    _ ≤ ENNReal.ofReal 4 *
          ∫⁻ z : Pos, ENNReal.ofReal ((1 + ‖z‖ ^ 2) ^ (-(4 / 2 : ℝ))) ∂volume := hconst
    _ = ENNReal.ofReal 4 * ENNReal.ofReal (trkX2_posInt 4) := by rw [hprofint]
    _ = ENNReal.ofReal (4 * trkX2_posInt 4) := by
        rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]

/-- Radial bound on the annulus `r < |z| ≤ 1`: `∫ |z|⁻⁴ dz ≤ 4 trkX2_posInt 4 / r`. -/
theorem trkL_lintegral_norm_inv_four_annulus (r : ℝ) (hr : 0 < r) :
    ∫⁻ z : Pos in (Metric.closedBall (0 : Pos) 1 \ Metric.closedBall (0 : Pos) r),
        ENNReal.ofReal ((‖z‖ ^ 4)⁻¹) ∂volume
      ≤ ENNReal.ofReal ((4 * trkX2_posInt 4) / r) := by
  let f : Pos → ℝ := fun z => (‖z‖ ^ 4)⁻¹
  let A : Set Pos := (Metric.closedBall (0 : Pos) r⁻¹) \ (Metric.closedBall (0 : Pos) 1)
  let B : Set Pos := Metric.closedBall (0 : Pos) 1 \ Metric.closedBall (0 : Pos) r
  have hAmeas : MeasurableSet A :=
    (Metric.isClosed_closedBall.measurableSet).diff Metric.isClosed_closedBall.measurableSet
  have hBmeas : MeasurableSet B :=
    (Metric.isClosed_closedBall.measurableSet).diff Metric.isClosed_closedBall.measurableSet
  have hAsub : A ⊆ (Metric.closedBall (0 : Pos) 1)ᶜ := fun _ hy => hy.2
  have hAB : r • A = B := by
    ext z
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne']
    constructor
    · intro hz
      have hzle : ‖r⁻¹ • z‖ ≤ r⁻¹ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hz.1
      have hzgt : 1 < ‖r⁻¹ • z‖ := by
        have : ¬ ‖r⁻¹ • z‖ ≤ 1 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hz.2
        exact lt_of_not_ge this
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)] at hzle hzgt
      constructor
      · change z ∈ Metric.closedBall (0 : Pos) 1
        rw [Metric.mem_closedBall, dist_zero_right]
        have hmul := mul_le_mul_of_nonneg_left hzle hr.le
        have h1 : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
        nlinarith
      · change z ∉ Metric.closedBall (0 : Pos) r
        rw [Metric.mem_closedBall, dist_zero_right]
        intro hle
        have hmul := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hr).le
        have h1 : r⁻¹ * r = 1 := inv_mul_cancel₀ hr.ne'
        nlinarith
    · intro hz
      have hz1 : ‖z‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hz.1
      have hzr : r < ‖z‖ := by
        have : ¬ ‖z‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hz.2
        exact lt_of_not_ge this
      constructor
      · change r⁻¹ • z ∈ Metric.closedBall (0 : Pos) r⁻¹
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hr)]
        nlinarith [inv_pos.mpr hr, hz1]
      · change r⁻¹ • z ∉ Metric.closedBall (0 : Pos) 1
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hr)]
        intro hle
        have hmul := mul_le_mul_of_nonneg_left hle hr.le
        have h1 : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
        nlinarith
  -- integrability on `A`
  have hAfin : volume A < ⊤ := by
    have hle : volume A ≤ volume (Metric.closedBall (0 : Pos) r⁻¹) :=
      measure_mono (fun z hz => hz.1)
    refine lt_of_le_of_lt hle ?_
    rw [EuclideanSpace.volume_closedBall_fin_three]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top (n := 3) ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top
  have hfmeas : Measurable f := by fun_prop
  have hIntA : IntegrableOn f A volume := by
    refine IntegrableOn.of_bound hAfin hfmeas.aestronglyMeasurable 1 ?_
    filter_upwards [MeasureTheory.ae_restrict_mem hAmeas] with y hy
    have hy1 : 1 < ‖y‖ := by
      have : ¬ ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy.2
      exact lt_of_not_ge this
    have hfpos : 0 ≤ f y := by
      dsimp [f]
      positivity
    have hle : f y ≤ 1 := by
      dsimp [f]
      have hpow : 1 ≤ ‖y‖ ^ 4 := one_le_pow₀ hy1.le
      exact inv_le_one_of_one_le₀ hpow
    rw [Real.norm_eq_abs, abs_of_nonneg hfpos]
    exact hle
  -- integrability on `B`
  have hBfin : volume B < ⊤ := by
    have hle : volume B ≤ volume (Metric.closedBall (0 : Pos) 1) :=
      measure_mono (fun z hz => hz.1)
    refine lt_of_le_of_lt hle ?_
    rw [EuclideanSpace.volume_closedBall_fin_three]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top (n := 3) ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top
  have hIntB : IntegrableOn f B volume := by
    refine IntegrableOn.of_bound hBfin hfmeas.aestronglyMeasurable (r⁻¹ ^ 4) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem hBmeas] with z hz
    have hzr : r < ‖z‖ := by
      have : ¬ ‖z‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hz.2
      exact lt_of_not_ge this
    have hfpos : 0 ≤ f z := by
      dsimp [f]
      positivity
    have hle : f z ≤ (r⁻¹) ^ 4 := by
      dsimp [f]
      have hpow : r ^ 4 ≤ ‖z‖ ^ 4 := by
        exact pow_le_pow_left₀ hr.le hzr.le 4
      have hinv : (‖z‖ ^ 4)⁻¹ ≤ (r ^ 4)⁻¹ := inv_anti₀ (by positivity) hpow
      simpa [inv_pow] using hinv
    rw [Real.norm_eq_abs, abs_of_nonneg hfpos]
    exact hle
  -- scaling
  have hscale := Measure.setIntegral_comp_smul_of_pos (μ := (volume : Measure Pos))
    (F := ℝ) f A hr
  rw [finrank_euclideanSpace_fin] at hscale
  have hf_smul : Set.EqOn (fun x : Pos => f (r • x)) (fun x : Pos => (r ^ 4)⁻¹ * f x) A := by
    intro x hx
    have hx1 : 1 < ‖x‖ := by
      have : ¬ ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx.2
      exact lt_of_not_ge this
    have hxpos : 0 < ‖x‖ := lt_trans zero_lt_one hx1
    have hnorms : ‖r • x‖ = r * ‖x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    dsimp [f]
    rw [hnorms, mul_pow]
    have hr4 : r ^ 4 ≠ 0 := pow_ne_zero 4 hr.ne'
    have hx4 : ‖x‖ ^ 4 ≠ 0 := pow_ne_zero 4 hxpos.ne'
    field_simp [hr4, hx4]
  have hleft_eq : ∫ x in A, f (r • x) ∂volume =
      ∫ x in A, (r ^ 4)⁻¹ * f x ∂volume :=
    setIntegral_congr_fun hAmeas hf_smul
  rw [hleft_eq, integral_const_mul] at hscale
  -- extract `∫_B f = r⁻¹ ∫_A f`
  have hIB : ∫ x in B, f x ∂volume = r⁻¹ * ∫ x in A, f x ∂volume := by
    have hscale' : (r ^ 4)⁻¹ * (∫ x in A, f x) =
        (r ^ 3)⁻¹ * (∫ x in B, f x) := by
      simpa [smul_eq_mul, hAB] using hscale
    have h1 : (r ^ 3) * ((r ^ 3)⁻¹ * ∫ x in B, f x) = ∫ x in B, f x := by
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 hr.ne'), one_mul]
    have h2 : (r ^ 3) * ((r ^ 4)⁻¹ * ∫ x in A, f x) =
        r⁻¹ * ∫ x in A, f x := by
      have hmul : r ^ 3 * (r ^ 4)⁻¹ = r⁻¹ := by
        rw [← inv_pow]
        field_simp [hr.ne']
      rw [← mul_assoc, hmul]
    rw [← h1, ← hscale', h2]
  -- bound `∫_A f ≤ 4 trkX2_posInt 4`
  have hIA_le : ∫ x in A, f x ∂volume ≤ 4 * trkX2_posInt 4 := by
    have hEq1 : ENNReal.ofReal (∫ x in A, f x ∂volume) =
        ∫⁻ x in A, ENNReal.ofReal (f x) ∂volume := by
      have hnn : 0 ≤ᵐ[volume.restrict A] f :=
        Filter.Eventually.of_forall fun x => by dsimp [f]; positivity
      exact ofReal_integral_eq_lintegral_ofReal hIntA hnn
    have hmono : ∫⁻ x in A, ENNReal.ofReal (f x) ∂volume ≤
        ∫⁻ x : Pos in (Metric.closedBall (0 : Pos) 1)ᶜ,
          ENNReal.ofReal ((‖x‖ ^ 4)⁻¹) ∂volume :=
      lintegral_mono_set (μ := (volume : Measure Pos)) hAsub
    have hle' : ENNReal.ofReal (∫ x in A, f x ∂volume) ≤
        ENNReal.ofReal (4 * trkX2_posInt 4) := by
      rw [hEq1]
      exact hmono.trans trkL_lintegral_norm_inv_four_outside
    have hnonneg : (0 : ℝ) ≤ 4 * trkX2_posInt 4 := by
      have := trkX2_posInt_nonneg 4
      positivity
    exact (ENNReal.ofReal_le_ofReal_iff hnonneg).mp hle'
  have hIB_le : ∫ x in B, f x ∂volume ≤ (4 * trkX2_posInt 4) / r := by
    rw [hIB]
    calc r⁻¹ * ∫ x in A, f x ∂volume
        ≤ r⁻¹ * (4 * trkX2_posInt 4) :=
          mul_le_mul_of_nonneg_left hIA_le (by positivity)
      _ = (4 * trkX2_posInt 4) / r := by ring
  have hEq2 : ENNReal.ofReal (∫ x in B, f x ∂volume) =
      ∫⁻ x in B, ENNReal.ofReal (f x) ∂volume := by
    have hnn : 0 ≤ᵐ[volume.restrict B] f :=
      Filter.Eventually.of_forall fun x => by dsimp [f]; positivity
    exact ofReal_integral_eq_lintegral_ofReal hIntB hnn
  calc ∫⁻ z : Pos in (Metric.closedBall (0 : Pos) 1 \ Metric.closedBall (0 : Pos) r),
        ENNReal.ofReal ((‖z‖ ^ 4)⁻¹) ∂volume
      = ENNReal.ofReal (∫ x in B, f x ∂volume) := hEq2.symm
    _ ≤ ENNReal.ofReal ((4 * trkX2_posInt 4) / r) := ENNReal.ofReal_le_ofReal hIB_le

end VPFPChaos.Tracking
