module

public import RieszChaos.Estimates.SignDefsPart1
public import RieszChaos.ProofsB.ScalarKernelBound
public import RieszChaos.ProofsB.DensityBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.PeakFunction

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace RieszChaos

/-- `∫_B^1 y⁻¹ dy = log(1/B)` for `0 < B`. -/
lemma s2_intervalIntegral_inv (B : ℝ) (hB : 0 < B) :
    ∫ y in B..(1 : ℝ), y⁻¹ = Real.log (1 / B) := by
  have hderiv : ∀ y ∈ Set.uIcc B (1 : ℝ), HasDerivAt Real.log (y⁻¹) y := by
    intro y hy
    simp only [Set.mem_uIcc, Set.mem_Icc] at hy
    have hypos : 0 < y := by
      rcases hy with ⟨h1, _⟩ | ⟨h1, _⟩
      · linarith
      · linarith
    simpa [one_div] using Real.hasDerivAt_log hypos.ne'
  have hint : IntervalIntegrable (fun y : ℝ => y⁻¹) volume B 1 := by
    apply ContinuousOn.intervalIntegrable
    rcases le_total B 1 with hle | hle
    · rw [Set.uIcc_of_le hle]
      refine ContinuousOn.inv₀ continuousOn_id ?_
      intro y hy
      exact (lt_of_lt_of_le hB hy.1).ne'
    · rw [Set.uIcc_of_ge hle]
      refine ContinuousOn.inv₀ continuousOn_id ?_
      intro y hy
      have : 0 < y := by linarith [hy.1]
      exact this.ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  rw [Real.log_one, Real.log_div one_ne_zero hB.ne']
  simp

/-- Elementary bound on `(0,1]`: `y^2 (B+y)^{-3+d} ≤ B^{-3+d} y^2` on `[0,B]`
and `≤ y⁻¹` on `[B,1]`. -/
lemma s2_radial_piece_le {B d : ℝ} (hB : 0 < B) (hB1 : B ≤ 1)
    (hd0 : 0 ≤ d) (_hd : d < 1 / 2) :
    (∫ y in (0 : ℝ)..B, y ^ 2 * (B + y) ^ (-3 + d)) ≤ 1 / 3 ∧
    (∫ y in B..(1 : ℝ), y ^ 2 * (B + y) ^ (-3 + d)) ≤ Real.log (1 / B) := by
  have hcont : ∀ a b : ℝ, 0 ≤ a → B ≤ b → ∀ y ∈ Set.uIcc a b, 0 < B + y := by
    intro a b ha hb y hy
    simp only [Set.mem_uIcc, Set.mem_Icc] at hy
    rcases hy with ⟨h1, _⟩ | ⟨h1, _⟩
    · linarith
    · linarith
  have hcontFun : ∀ a b : ℝ, (0 : ℝ) ≤ a → B ≤ b →
      ContinuousOn (fun y : ℝ => y ^ 2 * (B + y) ^ (-3 + d)) (Set.uIcc a b) := by
    intro a b ha hb
    refine ContinuousOn.mul (continuousOn_id.pow 2) ?_
    refine ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) ?_
    intro y hy
    left
    exact ne_of_gt (hcont a b ha hb y hy)
  -- first piece
  constructor
  · have hint0 : IntervalIntegrable (fun y : ℝ => y ^ 2 * (B + y) ^ (-3 + d)) volume 0 B :=
      (hcontFun 0 B le_rfl le_rfl).intervalIntegrable
    have hint1 : IntervalIntegrable (fun y : ℝ => y ^ 2 * B ^ (-3 + d)) volume 0 B := by
      have : Continuous (fun y : ℝ => y ^ 2 * B ^ (-3 + d)) := by fun_prop
      exact this.intervalIntegrable _ _
    have hmaj : ∀ y ∈ Set.Icc (0 : ℝ) B,
        y ^ 2 * (B + y) ^ (-3 + d) ≤ y ^ 2 * B ^ (-3 + d) := by
      intro y hy
      have hBpos : 0 < B + y := by linarith [hy.1]
      have hp : (B + y) ^ (-3 + d) ≤ B ^ (-3 + d) :=
        Real.rpow_le_rpow_of_nonpos hB (by linarith [hy.1]) (by linarith : -3 + d ≤ 0)
      exact mul_le_mul_of_nonneg_left hp (sq_nonneg y)
    have hm := intervalIntegral.integral_mono_on hB.le hint0 hint1 hmaj
    have hval : (∫ y in (0 : ℝ)..B, y ^ 2 * B ^ (-3 + d)) = 1 / 3 * B ^ d := by
      rw [intervalIntegral.integral_mul_const, integral_pow]
      norm_num
      have hB3 : (B : ℝ) ^ 3 = B ^ (3 : ℝ) := (Real.rpow_natCast B 3).symm
      rw [hB3]
      have hadd : B ^ (3 : ℝ) * B ^ (-3 + d) = B ^ d := by
        rw [← Real.rpow_add hB]
        congr 1
        ring
      calc B ^ (3 : ℝ) / 3 * B ^ (-3 + d)
          = (1 / 3) * (B ^ (3 : ℝ) * B ^ (-3 + d)) := by ring
        _ = 1 / 3 * B ^ d := by rw [hadd]
    rw [hval] at hm
    have hBd : B ^ d ≤ 1 := Real.rpow_le_one hB.le hB1 hd0
    calc (∫ y in (0 : ℝ)..B, y ^ 2 * (B + y) ^ (-3 + d))
        ≤ 1 / 3 * B ^ d := hm
      _ ≤ 1 / 3 * 1 := mul_le_mul_of_nonneg_left hBd (by norm_num)
      _ = 1 / 3 := by ring
  · have hcontB1 : ContinuousOn (fun y : ℝ => y ^ 2 * (B + y) ^ (-3 + d))
        (Set.uIcc B 1) := hcontFun B 1 hB.le hB1
    have hint0 : IntervalIntegrable (fun y : ℝ => y ^ 2 * (B + y) ^ (-3 + d)) volume B 1 :=
      hcontB1.intervalIntegrable
    have hintInv : IntervalIntegrable (fun y : ℝ => y⁻¹) volume B 1 := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hB1]
      refine ContinuousOn.inv₀ continuousOn_id ?_
      intro y hy
      exact (lt_of_lt_of_le hB hy.1).ne'
    have hmaj : ∀ y ∈ Set.Icc B (1 : ℝ),
        y ^ 2 * (B + y) ^ (-3 + d) ≤ y⁻¹ := by
      intro y hy
      have hypos : 0 < y := lt_of_lt_of_le hB hy.1
      have hp : (B + y) ^ (-3 + d) ≤ y ^ (-3 + d) :=
        Real.rpow_le_rpow_of_nonpos hypos (by linarith [hB.le]) (by linarith : -3 + d ≤ 0)
      have h1 : y ^ 2 * (B + y) ^ (-3 + d) ≤ y ^ 2 * y ^ (-3 + d) :=
        mul_le_mul_of_nonneg_left hp (sq_nonneg y)
      have heq : y ^ 2 * y ^ (-3 + d) = y ^ (-1 + d) := by
        rw [← Real.rpow_natCast y 2, ← Real.rpow_add hypos]
        congr 1
        norm_num
        ring
      have hle : y ^ (-1 + d) ≤ y⁻¹ := by
        have h := Real.rpow_le_rpow_of_exponent_ge hypos hy.2 (by linarith : (-1 : ℝ) ≤ -1 + d)
        simpa [Real.rpow_neg_one] using h
      linarith [h1, heq, hle]
    have hm := intervalIntegral.integral_mono_on hB1 hint0 hintInv hmaj
    rw [s2_intervalIntegral_inv B hB] at hm
    exact hm

/-- Integral of `(B + ‖Y‖)^{-3+d}` over the closed unit ball in `Pos` is
at most `3 V₁ (1/3 + log(1/B))`. -/
lemma s2_closedBall_M_integral_le {B d : ℝ} (hB : 0 < B) (hB1 : B ≤ 1)
    (hd0 : 0 ≤ d) (hd : d < 1 / 2) :
    ∫ Y : Pos, (Metric.closedBall (0 : Pos) 1).indicator
      (fun Y : Pos => (B + ‖Y‖) ^ (-3 + d)) Y ∂(volume : Measure Pos)
      ≤ 3 * (volume : Measure Pos).real (Metric.ball (0 : Pos) 1) *
          (1 / 3 + Real.log (1 / B)) := by
  let F : ℝ → ℝ := fun y => if y ≤ 1 then (B + y) ^ (-3 + d) else 0
  have hrad := SwarmM10.pos_radial_integral (F := F)
  have hclosed : ∫ Y : Pos, (Metric.closedBall (0 : Pos) 1).indicator
      (fun Y : Pos => (B + ‖Y‖) ^ (-3 + d)) Y ∂(volume : Measure Pos)
      = 3 * (volume : Measure Pos).real (Metric.ball (0 : Pos) 1) *
          ∫ y in Set.Ioi (0 : ℝ), y ^ (2 : ℝ) * F y := by
    calc ∫ Y : Pos, (Metric.closedBall (0 : Pos) 1).indicator
          (fun Y : Pos => (B + ‖Y‖) ^ (-3 + d)) Y ∂(volume : Measure Pos)
        = ∫ Y : Pos, F ‖Y‖ ∂(volume : Measure Pos) := by
          refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
          by_cases hY : ‖Y‖ ≤ 1
          · have hmem : Y ∈ Metric.closedBall (0 : Pos) 1 := by
              simpa [Metric.mem_closedBall, dist_eq_norm] using hY
            simp [F, hmem, hY]
          · have hmem : Y ∉ Metric.closedBall (0 : Pos) 1 := by
              simpa [Metric.mem_closedBall, dist_eq_norm] using hY
            simp [F, hmem, hY]
      _ = 3 * (volume : Measure Pos).real (Metric.ball (0 : Pos) 1) *
          ∫ y in Set.Ioi (0 : ℝ), y ^ (2 : ℝ) * F y := by exact hrad
  rw [hclosed]
  refine mul_le_mul_of_nonneg_left ?_ (by
    have hnn : 0 ≤ (volume : Measure Pos).real (Metric.ball (0 : Pos) 1) := by
      unfold Measure.real
      exact ENNReal.toReal_nonneg
    positivity)
  have hIoi_eq : (∫ y in Set.Ioi (0 : ℝ), y ^ (2 : ℝ) * F y)
      = ∫ y in Set.Ioc (0 : ℝ) 1, y ^ (2 : ℝ) * (B + y) ^ (-3 + d) := by
    have h1 : (∫ y in Set.Ioi (0 : ℝ), y ^ (2 : ℝ) * F y)
        = ∫ y in Set.Ioi (0 : ℝ), (Set.Ioc (0 : ℝ) 1).indicator
            (fun y : ℝ => y ^ (2 : ℝ) * (B + y) ^ (-3 + d)) y := by
      refine setIntegral_congr_fun measurableSet_Ioi ?_
      intro y hy
      have hypos : 0 < y := hy
      by_cases hy1 : y ≤ 1
      · have hmem : y ∈ Set.Ioc (0 : ℝ) 1 := ⟨hypos, hy1⟩
        simp [F, hy1, hmem]
      · have hmem : y ∉ Set.Ioc (0 : ℝ) 1 := fun h => hy1 h.2
        simp [F, hy1, hmem]
    rw [h1, setIntegral_indicator measurableSet_Ioc]
    have hEq : Set.Ioi (0 : ℝ) ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc (0 : ℝ) 1 := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h.1, h⟩
    rw [hEq]
  rw [hIoi_eq]
  have hfun2 : (fun y : ℝ => y ^ (2 : ℝ) * (B + y) ^ (-3 + d)) =
      fun y : ℝ => y ^ 2 * (B + y) ^ (-3 + d) := by
    funext y
    rw [Real.rpow_two]
  rw [hfun2]
  have hint_eq : (∫ y in Set.Ioc (0 : ℝ) 1, y ^ 2 * (B + y) ^ (-3 + d))
      = ∫ y in (0 : ℝ)..1, y ^ 2 * (B + y) ^ (-3 + d) :=
    (intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)).symm
  rw [hint_eq]
  have hcontB : IntervalIntegrable (fun y : ℝ => y ^ 2 * (B + y) ^ (-3 + d)) volume 0 B := by
    apply ContinuousOn.intervalIntegrable
    refine ContinuousOn.mul (continuousOn_id.pow 2) ?_
    refine ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) ?_
    intro y hy
    left
    simp only [Set.mem_uIcc, Set.mem_Icc] at hy
    rcases hy with hy | hy <;> linarith [hy.1]
  have hcontB1 : IntervalIntegrable (fun y : ℝ => y ^ 2 * (B + y) ^ (-3 + d)) volume B 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hB1]
    refine ContinuousOn.mul (continuousOn_id.pow 2) ?_
    refine ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) ?_
    intro y hy
    left
    have : (0 : ℝ) ≤ y := le_trans hB.le hy.1
    linarith
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hcontB hcontB1
  rw [← hsplit]
  have hp := s2_radial_piece_le hB hB1 hd0 hd
  linarith [hp.1, hp.2]

/-- Integrability of the radial kernel on the closed unit ball. -/
lemma s2_closedBall_kernel_integrable {B d : ℝ} (hB : 0 < B) (hd : d ≤ 3) :
    Integrable (fun Y : Pos => (Metric.closedBall (0 : Pos) 1).indicator
      (fun Y : Pos => (B + ‖Y‖) ^ (-3 + d)) Y) (volume : Measure Pos) := by
  rw [integrable_indicator_iff measurableSet_closedBall]
  refine Measure.integrableOn_of_bounded ?_ ?_ (M := B ^ (-3 + d)) ?_
  · exact (isCompact_closedBall (0 : Pos) 1).measure_lt_top.ne
  · refine Continuous.aestronglyMeasurable ?_
    refine Continuous.rpow_const ((continuous_const.add continuous_norm)) ?_
    intro Y
    left
    have : 0 ≤ ‖Y‖ := norm_nonneg Y
    linarith
  · refine Filter.Eventually.of_forall fun Y => ?_
    have hbase : B ≤ B + ‖Y‖ := by linarith [norm_nonneg Y]
    have hpos : 0 < B + ‖Y‖ := lt_of_lt_of_le hB hbase
    have hp : (B + ‖Y‖) ^ (-3 + d) ≤ B ^ (-3 + d) :=
      Real.rpow_le_rpow_of_nonpos hB hbase (by linarith : -3 + d ≤ 0)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
    exact hp

/-- Translated radial kernel integral on the unit ball around `ξ`. -/
lemma s2_radial_integral_shift_le {B d : ℝ} (hB : 0 < B) (hB1 : B ≤ 1)
    (hd0 : 0 ≤ d) (hd : d < 1 / 2) (ξ : Pos) :
    (∫ x : Pos, (Metric.closedBall (0 : Pos) 1).indicator
        (fun Y : Pos => (B + ‖Y‖) ^ (-3 + d)) (ξ - x)
        ∂(volume : Measure Pos))
      ≤ 3 * (volume : Measure Pos).real (Metric.ball (0 : Pos) 1) *
          (1 / 3 + Real.log (1 / B)) := by
  have h := MeasureTheory.integral_sub_left_eq_self
    (fun Y : Pos => (Metric.closedBall (0 : Pos) 1).indicator
      (fun Y : Pos => (B + ‖Y‖) ^ (-3 + d)) Y)
    (volume : Measure Pos) ξ
  rw [h]
  exact s2_closedBall_M_integral_le hB hB1 hd0 hd

end RieszChaos
