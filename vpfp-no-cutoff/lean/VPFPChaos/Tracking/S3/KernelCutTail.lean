module

public import VPFPChaos.Tracking.S3.KernelCutBasic
public import VPFPChaos.Tracking.A2.KernelUniform
public import VPFPChaos.Tracking.A3.Pairing
public import VPFPChaos.Tracking.A3.Coupling
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Lipschitz truncation of the Coulomb kernel: integral tail estimates

For the truncation `trkS3_cutK h` of `KernelCutBasic`, this module computes the unit
ball mass of `kC`, proves the vanishing-ball integral formula and bounds the difference
`kC - trkS3_cutK h` against any measure dominated by `M • volume`.

Main declarations: `trkS3_setlintegral_kC_closedBall`,
`trkS3_lintegral_cutK_sub_le`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.S3

open CoulombCutoff MeasureTheory Set Metric Filter Topology
open VPFPChaos.Tracking.A2 VPFPChaos.Tracking.A3
open scoped NNReal ENNReal

/-- Integral of `‖kC‖` over the unit ball, in `ℝ≥0∞`. -/
noncomputable def trkS3_kCUnitMass : ℝ≥0∞ :=
  ∫⁻ z : Pos, (Metric.closedBall (0 : Pos) 1).indicator
    (fun z => ENNReal.ofReal ‖kC z‖) z ∂volume

/-- The same integral as a real constant. -/
noncomputable def trkS3_kCUnitInt : ℝ := trkS3_kCUnitMass.toReal

/-- The unit-ball integral of `‖kC‖` is finite. -/
lemma trkS3_kCUnitMass_lt_top : trkS3_kCUnitMass < ⊤ := by
  unfold trkS3_kCUnitMass
  rw [lintegral_indicator measurableSet_closedBall]
  have hsub : Metric.closedBall (0 : Pos) 1 ⊆ Metric.ball (0 : Pos) 2 := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hint : IntegrableOn (fun z : Pos => kC z) (Metric.ball (0 : Pos) 2) volume :=
    trkA3_pair_integrableOn_kC_ball
  have hint1 : IntegrableOn (fun z : Pos => ‖kC z‖) (Metric.closedBall (0 : Pos) 1) volume :=
    (hint.mono_set hsub).norm
  have hfin := hint1.hasFiniteIntegral
  rw [HasFiniteIntegral] at hfin
  convert hfin using 1
  refine setLIntegral_congr_fun measurableSet_closedBall fun z _ => ?_
  rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _)]

/-- The real constant `trkS3_kCUnitInt` is nonnegative. -/
lemma trkS3_kCUnitInt_nonneg : 0 ≤ trkS3_kCUnitInt :=
  ENNReal.toReal_nonneg

/-- `trkS3_kCUnitInt` realises the finite unit-ball mass. -/
lemma trkS3_ofReal_kCUnitInt : ENNReal.ofReal trkS3_kCUnitInt = trkS3_kCUnitMass := by
  unfold trkS3_kCUnitInt
  exact ENNReal.ofReal_toReal (ne_of_lt trkS3_kCUnitMass_lt_top)

/-- Change of variables for the closed ball under `z ↦ x + r z`. -/
lemma trkS3_map_affine_volume (x : Pos) {r : ℝ} (hr : 0 < r) :
    Measure.map (fun z : Pos => x + r • z) (volume : Measure Pos) =
      ENNReal.ofReal ((r ^ 3)⁻¹) • (volume : Measure Pos) := by
  have hfr : Module.finrank ℝ Pos = 3 := by simp
  have hsm : Measure.map (fun z : Pos => r • z) (volume : Measure Pos) =
      ENNReal.ofReal ((r ^ 3)⁻¹) • (volume : Measure Pos) := by
    have h := Measure.map_addHaar_smul (μ := (volume : Measure Pos)) hr.ne'
    rw [hfr] at h
    have habs : |((r ^ (3 : ℕ))⁻¹)| = (r ^ 3)⁻¹ := by
      rw [abs_of_pos (by positivity)]
    simpa [habs] using h
  have htr : Measure.map (fun y : Pos => x + y) (volume : Measure Pos) =
      (volume : Measure Pos) := by
    have h := map_add_right_eq_self (volume : Measure Pos) x
    simpa [add_comm] using h
  have hcomp : (fun z : Pos => x + r • z) = (fun y : Pos => x + y) ∘ (fun z : Pos => r • z) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop : Measurable fun y : Pos => x + y)
    (by fun_prop : Measurable fun z : Pos => r • z), hsm,
    Measure.map_smul (ENNReal.ofReal ((r ^ 3)⁻¹))
      (by fun_prop : AEMeasurable (fun y : Pos => x + y) volume), htr]

/-- The scaled integral identity for the Coulomb kernel on a closed ball. -/
lemma trkS3_setlintegral_kC_closedBall (x : Pos) {r : ℝ} (hr : 0 < r) :
    ∫⁻ y in Metric.closedBall x r, ENNReal.ofReal ‖kC (x - y)‖ ∂volume
      = ENNReal.ofReal (r * trkS3_kCUnitInt) := by
  let F : Pos → ℝ≥0∞ := fun y =>
    (Metric.closedBall x r).indicator (fun y => ENNReal.ofReal ‖kC (x - y)‖) y
  let G : Pos → ℝ≥0∞ := fun z =>
    (Metric.closedBall (0 : Pos) 1).indicator (fun z => ENNReal.ofReal ‖kC z‖) z
  let φ : Pos → Pos := fun z => x + r • z
  have hFmeas : Measurable F := by
    refine Measurable.indicator ?_ measurableSet_closedBall
    have hk : Measurable (fun y : Pos => kC (x - y)) :=
      trkA3_pair_measurable_kC.comp (measurable_const.sub measurable_id)
    exact ENNReal.measurable_ofReal.comp hk.norm
  have hGmeas : Measurable G := by
    refine Measurable.indicator ?_ measurableSet_closedBall
    exact ENNReal.measurable_ofReal.comp trkA3_pair_measurable_kC.norm
  have hφmeas : Measurable φ := by fun_prop
  have hmapφ := trkS3_map_affine_volume x hr
  have hmem_iff : ∀ z : Pos, φ z ∈ Metric.closedBall x r ↔ z ∈ Metric.closedBall (0 : Pos) 1 := by
    intro z
    rw [Metric.mem_closedBall, dist_eq_norm, Metric.mem_closedBall, dist_zero_right]
    show ‖x + r • z - x‖ ≤ r ↔ ‖z‖ ≤ 1
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    constructor <;> intro h <;> nlinarith [hr]
  have hFφ : ∀ z : Pos, F (φ z) = ENNReal.ofReal ((r ^ 2)⁻¹) * G z := by
    intro z
    by_cases hz : z ∈ Metric.closedBall (0 : Pos) 1
    · have hz' : φ z ∈ Metric.closedBall x r := (hmem_iff z).mpr hz
      have hFval : F (φ z) = ENNReal.ofReal ‖kC (x - φ z)‖ := by
        dsimp [F]
        rw [Set.indicator_of_mem hz']
      have hGval : G z = ENNReal.ofReal ‖kC z‖ := by
        dsimp [G]
        rw [Set.indicator_of_mem hz]
      rw [hFval, hGval, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have harg : x - φ z = -(r • z) := by dsimp [φ]; abel
      rw [harg]
      have hnorm : ‖-(r • z)‖ = r * ‖z‖ := by
        rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      have hnorm2 : ‖z‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hz
      rw [trkA3_pair_norm_kC, trkA3_pair_norm_kC, hnorm]
      have h1 : ((r * ‖z‖) ^ 2)⁻¹ = (r ^ 2)⁻¹ * (‖z‖ ^ 2)⁻¹ := by
        rw [mul_pow, mul_inv]
      rw [show ((r * ‖z‖) ^ (-(2 : ℝ))) = ((r * ‖z‖) ^ 2)⁻¹ by
            rw [Real.rpow_neg (mul_nonneg hr.le (norm_nonneg z)),
              show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
      rw [show ‖z‖ ^ (-(2 : ℝ)) = (‖z‖ ^ 2)⁻¹ by
            rw [Real.rpow_neg (norm_nonneg z),
              show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
      rw [h1]
    · have hz' : φ z ∉ Metric.closedBall x r := by
        rwa [hmem_iff]
      have hFval : F (φ z) = 0 := by
        dsimp [F]
        rw [Set.indicator_of_notMem hz']
      have hGval : G z = 0 := by
        dsimp [G]
        rw [Set.indicator_of_notMem hz]
      rw [hFval, hGval, mul_zero]
  have h1 : ∫⁻ z : Pos, F (φ z) ∂volume =
      ∫⁻ y : Pos, F y ∂(Measure.map φ (volume : Measure Pos)) :=
    (lintegral_map hFmeas hφmeas).symm
  have h2 : ∫⁻ y : Pos, F y ∂(Measure.map φ (volume : Measure Pos)) =
      ENNReal.ofReal ((r ^ 3)⁻¹) * ∫⁻ y : Pos, F y ∂volume := by
    rw [hmapφ, lintegral_smul_measure, smul_eq_mul]
  have h3 : ∫⁻ z : Pos, F (φ z) ∂volume =
      ENNReal.ofReal ((r ^ 2)⁻¹) * ∫⁻ z : Pos, G z ∂volume := by
    simp_rw [hFφ]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hmain : ENNReal.ofReal ((r ^ 3)⁻¹) * ∫⁻ y : Pos, F y ∂volume =
      ENNReal.ofReal ((r ^ 2)⁻¹) * trkS3_kCUnitMass := by
    calc ENNReal.ofReal ((r ^ 3)⁻¹) * ∫⁻ y : Pos, F y ∂volume
        = ∫⁻ y : Pos, F y ∂(Measure.map φ (volume : Measure Pos)) := h2.symm
      _ = ∫⁻ z : Pos, F (φ z) ∂volume := h1.symm
      _ = ENNReal.ofReal ((r ^ 2)⁻¹) * ∫⁻ z : Pos, G z ∂volume := h3
      _ = ENNReal.ofReal ((r ^ 2)⁻¹) * trkS3_kCUnitMass := rfl
  have htarget : ENNReal.ofReal ((r ^ 3)⁻¹) * ENNReal.ofReal (r * trkS3_kCUnitInt) =
      ENNReal.ofReal ((r ^ 2)⁻¹) * trkS3_kCUnitMass := by
    have hL : ENNReal.ofReal ((r ^ 3)⁻¹) * ENNReal.ofReal (r * trkS3_kCUnitInt) =
        ENNReal.ofReal ((r ^ 3)⁻¹ * (r * trkS3_kCUnitInt)) :=
      (ENNReal.ofReal_mul (by positivity)).symm
    have hR : ENNReal.ofReal ((r ^ 2)⁻¹) * trkS3_kCUnitMass =
        ENNReal.ofReal ((r ^ 2)⁻¹ * trkS3_kCUnitInt) := by
      rw [← trkS3_ofReal_kCUnitInt]
      exact (ENNReal.ofReal_mul (by positivity)).symm
    rw [hL, hR]
    congr 1
    field_simp [hr.ne']
  have hc0 : ENNReal.ofReal ((r ^ 3)⁻¹) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hctop : ENNReal.ofReal ((r ^ 3)⁻¹) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hF_eq : ∫⁻ y : Pos, F y ∂volume = ENNReal.ofReal (r * trkS3_kCUnitInt) :=
    (ENNReal.mul_right_inj hc0 hctop).mp (hmain.trans htarget.symm)
  have h4 : ∫⁻ y in Metric.closedBall x r, ENNReal.ofReal ‖kC (x - y)‖ ∂volume =
      ∫⁻ y : Pos, F y ∂volume := by
    dsimp [F]
    rw [lintegral_indicator measurableSet_closedBall]
  rw [h4, hF_eq]

/-- Pointwise domination of the truncation error by the singular kernel inside `ball 0 (2h)`. -/
lemma trkS3_cutK_sub_kC_indicator_le {h : ℝ} (hh : 0 < h) (z : Pos) :
    ‖kC z - trkS3_cutK h z‖ ≤
      (Metric.closedBall (0 : Pos) (2 * h)).indicator (fun z => ‖kC z‖) z := by
  have hp := trkS3_cutK_sub_kC_le hh z
  by_cases hz : ‖z‖ < 2 * h
  · rw [if_pos hz] at hp
    have hmem : z ∈ Metric.closedBall (0 : Pos) (2 * h) := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hz.le
    rw [Set.indicator_of_mem hmem]
    exact hp
  · rw [if_neg hz] at hp
    have hge : 2 * h ≤ ‖z‖ := le_of_not_gt hz
    rcases eq_or_lt_of_le hge with heq | hgt
    · have hmem : z ∈ Metric.closedBall (0 : Pos) (2 * h) := by
        rw [Metric.mem_closedBall, dist_zero_right, ← heq]
      rw [Set.indicator_of_mem hmem]
      exact hp.trans (norm_nonneg _)
    · have hnot : z ∉ Metric.closedBall (0 : Pos) (2 * h) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact not_le.mpr hgt
      rw [Set.indicator_of_notMem hnot]
      exact hp

/-- Integral bound for the truncation error against any measure bounded by `M` times
Lebesgue measure. -/
lemma trkS3_lintegral_cutK_sub_le {μ : Measure Pos} {M : ℝ}
    (hM : 0 ≤ M) (hμ : μ ≤ ENNReal.ofReal M • (volume : Measure Pos))
    (x : Pos) {h : ℝ} (hh : 0 < h) :
    ∫⁻ y : Pos, ENNReal.ofReal ‖kC (x - y) - trkS3_cutK h (x - y)‖ ∂μ
      ≤ ENNReal.ofReal (M * (2 * h * trkS3_kCUnitInt)) := by
  have hpt : ∀ y : Pos,
      ENNReal.ofReal ‖kC (x - y) - trkS3_cutK h (x - y)‖ ≤
        (Metric.closedBall x (2 * h)).indicator
          (fun y => ENNReal.ofReal ‖kC (x - y)‖) y := by
    intro y
    by_cases hmem : x - y ∈ Metric.closedBall (0 : Pos) (2 * h)
    · have hmem' : y ∈ Metric.closedBall x (2 * h) := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hmem ⊢
        simpa [norm_sub_rev] using hmem
      have hle := trkS3_cutK_sub_kC_indicator_le hh (x - y)
      rw [Set.indicator_of_mem hmem] at hle
      rw [Set.indicator_of_mem hmem' (fun y => ENNReal.ofReal ‖kC (x - y)‖)]
      exact ENNReal.ofReal_le_ofReal hle
    · have hmem' : y ∉ Metric.closedBall x (2 * h) := by
        intro hy
        rw [Metric.mem_closedBall, dist_eq_norm] at hy
        exact hmem (by
          rw [Metric.mem_closedBall, dist_zero_right]
          simpa [norm_sub_rev] using hy)
      have hle := trkS3_cutK_sub_kC_indicator_le hh (x - y)
      rw [Set.indicator_of_notMem hmem] at hle
      rw [Set.indicator_of_notMem hmem' (fun y => ENNReal.ofReal ‖kC (x - y)‖)]
      have h0 : ‖kC (x - y) - trkS3_cutK h (x - y)‖ = 0 :=
        le_antisymm hle (norm_nonneg _)
      rw [h0, ENNReal.ofReal_zero]
  calc ∫⁻ y : Pos, ENNReal.ofReal ‖kC (x - y) - trkS3_cutK h (x - y)‖ ∂μ
      ≤ ∫⁻ y : Pos, (Metric.closedBall x (2 * h)).indicator
          (fun y => ENNReal.ofReal ‖kC (x - y)‖) y ∂μ := lintegral_mono hpt
    _ ≤ ENNReal.ofReal M * ∫⁻ y : Pos, (Metric.closedBall x (2 * h)).indicator
          (fun y => ENNReal.ofReal ‖kC (x - y)‖) y ∂volume :=
        trkA3_lintegral_le_smul_of_measure_le hμ
    _ = ENNReal.ofReal M * ENNReal.ofReal (2 * h * trkS3_kCUnitInt) := by
        rw [lintegral_indicator measurableSet_closedBall]
        rw [trkS3_setlintegral_kC_closedBall x (by positivity)]
    _ = ENNReal.ofReal (M * (2 * h * trkS3_kCUnitInt)) := by
        rw [← ENNReal.ofReal_mul hM]

end VPFPChaos.Tracking.S3
