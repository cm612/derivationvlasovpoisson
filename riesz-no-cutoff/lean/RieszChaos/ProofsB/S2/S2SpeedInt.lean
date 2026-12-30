module

public import RieszChaos.Estimates.SignDefsPart1
public import RieszChaos.ProofsB.ScalarKernelBound
public import RieszChaos.ProofsB.DensityBounds
public import Mathlib.MeasureTheory.Integral.PeakFunction
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace RieszChaos

/-- Radial form of `ρ_l`. -/
noncomputable def s2RhoR (θ y : ℝ) : ℝ :=
  Real.sqrt ((θ ^ 2 + y ^ 2) / (1 + y ^ 2))

lemma s2RhoR_pos {θ y : ℝ} (hθ : 0 < θ) : 0 < s2RhoR θ y := by
  unfold s2RhoR
  apply Real.sqrt_pos.mpr
  positivity

lemma s2_predictionRho_eq_s2RhoR (row : ScalesRow) (N : ℕ) (lval : ℝ) (W : Pos) :
    predictionRho row N lval W = s2RhoR (predictionTheta row N lval) ‖W‖ := by
  rfl

/-- `ρ_l(W) ≥ θ_l` when `θ_l ≤ 1`. -/
lemma s2RhoR_ge_theta {θ y : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    θ ≤ s2RhoR θ y := by
  unfold s2RhoR
  have hpos : 0 ≤ (θ ^ 2 + y ^ 2) / (1 + y ^ 2) := by positivity
  have hθsq : θ ^ 2 ≤ 1 := by nlinarith [hθ0, hθ1]
  have hmul : θ ^ 2 * y ^ 2 ≤ y ^ 2 := by
    calc θ ^ 2 * y ^ 2 ≤ 1 * y ^ 2 := mul_le_mul_of_nonneg_right hθsq (sq_nonneg y)
      _ = y ^ 2 := one_mul _
  have hsq : θ ^ 2 ≤ (θ ^ 2 + y ^ 2) / (1 + y ^ 2) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + y ^ 2)]
    nlinarith [hmul]
  have hsq2 : θ ^ 2 ≤ (Real.sqrt ((θ ^ 2 + y ^ 2) / (1 + y ^ 2))) ^ 2 := by
    rwa [Real.sq_sqrt hpos]
  exact (sq_le_sq₀ hθ0.le (Real.sqrt_nonneg _)).mp hsq2

/-- `ρ_l(W) ≤ 1` when `θ_l ≤ 1`. -/
lemma s2RhoR_le_one {θ y : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    s2RhoR θ y ≤ 1 := by
  unfold s2RhoR
  have hpos : 0 ≤ (θ ^ 2 + y ^ 2) / (1 + y ^ 2) := by positivity
  have hθsq : θ ^ 2 ≤ 1 := by nlinarith [hθ0, hθ1]
  have hsq : (θ ^ 2 + y ^ 2) / (1 + y ^ 2) ≤ (1 : ℝ) ^ 2 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 1 + y ^ 2)]
    nlinarith [hθsq]
  have hsq2 : (Real.sqrt ((θ ^ 2 + y ^ 2) / (1 + y ^ 2))) ^ 2 ≤ (1 : ℝ) ^ 2 := by
    rwa [Real.sq_sqrt hpos]
  exact (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp hsq2

/-- For `0 ≤ y ≤ 1`, `ρ_l(y) ≥ y / √2`. -/
lemma s2RhoR_ge_div_sqrt_two {θ y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    y / Real.sqrt 2 ≤ s2RhoR θ y := by
  unfold s2RhoR
  have hpos : 0 ≤ (θ ^ 2 + y ^ 2) / (1 + y ^ 2) := by positivity
  have hsq : (y / Real.sqrt 2) ^ 2 ≤ (θ ^ 2 + y ^ 2) / (1 + y ^ 2) := by
    have hden : 1 + y ^ 2 ≤ 2 := by nlinarith [sq_nonneg y, hy1]
    have hdenpos : (0 : ℝ) < 1 + y ^ 2 := by positivity
    have h1 : y ^ 2 / 2 ≤ y ^ 2 / (1 + y ^ 2) := by
      have : y ^ 2 * (1 / 2) ≤ y ^ 2 * (1 / (1 + y ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg y)
        rw [one_div, one_div]
        exact inv_anti₀ hdenpos hden
      simpa [div_eq_mul_inv] using this
    have hnum : θ ^ 2 + y ^ 2 ≥ y ^ 2 := by nlinarith [sq_nonneg θ]
    have : y ^ 2 / (1 + y ^ 2) ≤ (θ ^ 2 + y ^ 2) / (1 + y ^ 2) := by
      gcongr
    have hs2 : (y / Real.sqrt 2) ^ 2 = y ^ 2 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hs2]
    linarith
  have hsq2 : (y / Real.sqrt 2) ^ 2 ≤
      (Real.sqrt ((θ ^ 2 + y ^ 2) / (1 + y ^ 2))) ^ 2 := by
    rwa [Real.sq_sqrt hpos]
  have hy2 : 0 ≤ y / Real.sqrt 2 := by positivity
  exact (sq_le_sq₀ hy2 (Real.sqrt_nonneg _)).mp hsq2


/-- Integral of `ρ_l^{-q}` over the closed unit velocity ball is bounded
uniformly in `θ` for `0 < q < 3`. -/
lemma s2_speed_ball_integral_le {θ q : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hq0 : 0 ≤ q) (hq3 : q < 3) :
    (∫ W : Pos, (Metric.closedBall (0 : Pos) 1).indicator
        (fun W : Pos => s2RhoR θ ‖W‖ ^ (-q)) W ∂(volume : Measure Pos))
      ≤ 3 * (volume : Measure Pos).real (Metric.ball (0 : Pos) 1) *
          (1 / 3 + (Real.sqrt 2) ^ q / (3 - q)) := by
  let F : ℝ → ℝ := fun y => if y ≤ 1 then s2RhoR θ y ^ (-q) else 0
  have hrad := SwarmM10.pos_radial_integral (F := F)
  have hclosed : (∫ W : Pos, (Metric.closedBall (0 : Pos) 1).indicator
        (fun W : Pos => s2RhoR θ ‖W‖ ^ (-q)) W ∂(volume : Measure Pos))
      = 3 * (volume : Measure Pos).real (Metric.ball (0 : Pos) 1) *
          ∫ y in Set.Ioi (0 : ℝ), y ^ (2 : ℝ) * F y := by
    calc (∫ W : Pos, (Metric.closedBall (0 : Pos) 1).indicator
          (fun W : Pos => s2RhoR θ ‖W‖ ^ (-q)) W ∂(volume : Measure Pos))
        = ∫ W : Pos, F ‖W‖ ∂(volume : Measure Pos) := by
          refine integral_congr_ae (Eventually.of_forall fun W => ?_)
          by_cases hW : ‖W‖ ≤ 1
          · have hmem : W ∈ Metric.closedBall (0 : Pos) 1 := by
              simpa [Metric.mem_closedBall, dist_eq_norm] using hW
            simp [F, hmem, hW]
          · have hmem : W ∉ Metric.closedBall (0 : Pos) 1 := by
              simpa [Metric.mem_closedBall, dist_eq_norm] using hW
            simp [F, hmem, hW]
      _ = 3 * (volume : Measure Pos).real (Metric.ball (0 : Pos) 1) *
          ∫ y in Set.Ioi (0 : ℝ), y ^ (2 : ℝ) * F y := hrad
  rw [hclosed]
  refine mul_le_mul_of_nonneg_left ?_ (by
    have hnn : 0 ≤ (volume : Measure Pos).real (Metric.ball (0 : Pos) 1) :=
      measureReal_nonneg
    positivity)
  have hcont : Continuous (fun y : ℝ => y ^ 2 * s2RhoR θ y ^ (-q)) := by
    have hρ : Continuous (fun y : ℝ => s2RhoR θ y) := by
      unfold s2RhoR
      refine Continuous.sqrt ?_
      refine Continuous.div ?_ ?_ ?_
      · exact continuous_const.add (continuous_id.pow 2)
      · exact continuous_const.add (continuous_id.pow 2)
      · intro y; positivity
    have hrp : Continuous (fun y : ℝ => s2RhoR θ y ^ (-q)) := by
      refine Continuous.rpow_const hρ ?_
      intro y; left; exact (s2RhoR_pos hθ0).ne'
    exact (continuous_id.pow 2).mul hrp
  -- rewrite the set integral as an interval integral
  have hIoi_eq : (∫ y in Set.Ioi (0 : ℝ), y ^ (2 : ℝ) * F y)
      = ∫ y in Set.Ioc (0 : ℝ) 1, y ^ (2 : ℝ) * s2RhoR θ y ^ (-q) := by
    have h1 : (∫ y in Set.Ioi (0 : ℝ), y ^ (2 : ℝ) * F y)
        = ∫ y in Set.Ioi (0 : ℝ), (Set.Ioc (0 : ℝ) 1).indicator
            (fun y : ℝ => y ^ (2 : ℝ) * s2RhoR θ y ^ (-q)) y := by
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
  have hfun2 : (fun y : ℝ => y ^ (2 : ℝ) * s2RhoR θ y ^ (-q)) =
      fun y : ℝ => y ^ 2 * s2RhoR θ y ^ (-q) := by
    funext y; rw [Real.rpow_two]
  rw [hfun2]
  have hint_eq : (∫ y in Set.Ioc (0 : ℝ) 1, y ^ 2 * s2RhoR θ y ^ (-q))
      = ∫ y in (0 : ℝ)..1, y ^ 2 * s2RhoR θ y ^ (-q) :=
    (intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)).symm
  rw [hint_eq]
  have hint : IntervalIntegrable (fun y : ℝ => y ^ 2 * s2RhoR θ y ^ (-q)) volume 0 1 :=
    hcont.intervalIntegrable 0 1
  have hint0θ : IntervalIntegrable (fun y : ℝ => y ^ 2 * s2RhoR θ y ^ (-q)) volume 0 θ :=
    hcont.intervalIntegrable 0 θ
  have hintθ1 : IntervalIntegrable (fun y : ℝ => y ^ 2 * s2RhoR θ y ^ (-q)) volume θ 1 :=
    hcont.intervalIntegrable θ 1
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint0θ hintθ1
  rw [← hsplit]
  -- first half: `[0,θ]`
  have hfirst : (∫ y in (0 : ℝ)..θ, y ^ 2 * s2RhoR θ y ^ (-q)) ≤ 1 / 3 := by
    have hmaj : ∀ y ∈ Set.Icc (0 : ℝ) θ,
        y ^ 2 * s2RhoR θ y ^ (-q) ≤ y ^ 2 * θ ^ (-q) := by
      intro y hy
      have hρge : θ ≤ s2RhoR θ y := s2RhoR_ge_theta hθ0 hθ1
      have hpow : s2RhoR θ y ^ (-q) ≤ θ ^ (-q) :=
        Real.rpow_le_rpow_of_nonpos hθ0 hρge (by linarith : -q ≤ 0)
      exact mul_le_mul_of_nonneg_left hpow (sq_nonneg y)
    have hcontθ : ContinuousOn (fun y : ℝ => y ^ 2 * s2RhoR θ y ^ (-q)) (Set.uIcc 0 θ) :=
      hcont.continuousOn.mono (by
        have := Set.uIcc_of_le hθ0.le
        exact subset_univ _)
    have hint0 : IntervalIntegrable (fun y : ℝ => y ^ 2 * s2RhoR θ y ^ (-q)) volume 0 θ :=
      hcont.intervalIntegrable 0 θ
    have hintc : IntervalIntegrable (fun y : ℝ => y ^ 2 * θ ^ (-q)) volume 0 θ := by
      have hc : Continuous (fun y : ℝ => y ^ 2 * θ ^ (-q)) := by fun_prop
      exact hc.intervalIntegrable 0 θ
    have hm := intervalIntegral.integral_mono_on hθ0.le hint0 hintc hmaj
    have hval : (∫ y in (0 : ℝ)..θ, y ^ 2 * θ ^ (-q)) = θ ^ 3 / 3 * θ ^ (-q) := by
      rw [intervalIntegral.integral_mul_const, integral_pow]
      norm_num
    rw [hval] at hm
    have hpowle : θ ^ 3 ≤ θ ^ q := by
      have h3 : (θ : ℝ) ^ (3 : ℝ) ≤ θ ^ q :=
        Real.rpow_le_rpow_of_exponent_ge hθ0 hθ1 (by linarith)
      have hEq : (θ : ℝ) ^ (3 : ℝ) = θ ^ 3 := Real.rpow_natCast θ 3
      rwa [hEq] at h3
    have hqpos : 0 < θ ^ q := Real.rpow_pos_of_pos hθ0 q
    have hterm_le : θ ^ 3 / 3 * θ ^ (-q) ≤ 1 / 3 := by
      have hdiv : θ ^ 3 / θ ^ q ≤ 1 := by
        rw [div_le_one hqpos]; exact hpowle
      have heq : θ ^ 3 / 3 * θ ^ (-q) = (θ ^ 3 / θ ^ q) / 3 := by
        rw [Real.rpow_neg hθ0.le q]
        field_simp [hqpos.ne']
      rw [heq]; linarith
    linarith
  -- second half: `[θ,1]`
  have hsecond : (∫ y in θ..(1 : ℝ), y ^ 2 * s2RhoR θ y ^ (-q)) ≤
      (Real.sqrt 2) ^ q / (3 - q) := by
    have hmaj : ∀ y ∈ Set.Icc θ 1,
        y ^ 2 * s2RhoR θ y ^ (-q) ≤ (Real.sqrt 2) ^ q * y ^ (2 - q) := by
      intro y hy
      have hypos : 0 < y := lt_of_lt_of_le hθ0 hy.1
      have hy0 : 0 ≤ y := hypos.le
      have hy1 : y ≤ 1 := hy.2
      have hρge : y / Real.sqrt 2 ≤ s2RhoR θ y := s2RhoR_ge_div_sqrt_two hy0 hy1
      have hρpos : 0 < s2RhoR θ y := s2RhoR_pos hθ0
      have hdivpos : 0 < y / Real.sqrt 2 := by positivity
      have hpow : s2RhoR θ y ^ (-q) ≤ (y / Real.sqrt 2) ^ (-q) :=
        Real.rpow_le_rpow_of_nonpos hdivpos hρge (by linarith : -q ≤ 0)
      have hdivpow : (y / Real.sqrt 2) ^ (-q) =
          (Real.sqrt 2) ^ q * y ^ (-q) := by
        rw [Real.div_rpow hy0 (by positivity : (0 : ℝ) ≤ Real.sqrt 2)]
        rw [Real.rpow_neg hy0 q, Real.rpow_neg (Real.sqrt_nonneg 2) q]
        rw [div_eq_mul_inv, inv_inv]
        ring
      have hyeq : y ^ 2 * y ^ (-q) = y ^ (2 - q) := by
        rw [← Real.rpow_natCast y 2, ← Real.rpow_add hypos]
        congr 1
      calc y ^ 2 * s2RhoR θ y ^ (-q)
          ≤ y ^ 2 * ((y / Real.sqrt 2) ^ (-q)) :=
            mul_le_mul_of_nonneg_left hpow (sq_nonneg y)
        _ = (Real.sqrt 2) ^ q * (y ^ 2 * y ^ (-q)) := by
            rw [hdivpow]; ring
        _ = (Real.sqrt 2) ^ q * y ^ (2 - q) := by rw [hyeq]
    have hpowcont : ContinuousOn (fun y : ℝ => y ^ (2 - q)) (Set.uIcc θ 1) := by
      have huI : Set.uIcc θ 1 = Set.Icc θ 1 := Set.uIcc_of_le hθ1
      rw [huI]
      refine ContinuousOn.rpow_const continuousOn_id ?_
      intro y hy
      left
      have hy1 : θ ≤ y := hy.1
      linarith [hθ0]
    have hmajcont : ContinuousOn (fun y : ℝ => (Real.sqrt 2) ^ q * y ^ (2 - q)) (Set.uIcc θ 1) :=
      continuousOn_const.mul hpowcont
    have hmajint : IntervalIntegrable (fun y : ℝ => (Real.sqrt 2) ^ q * y ^ (2 - q))
        volume θ 1 :=
      hmajcont.intervalIntegrable
    have hmono := intervalIntegral.integral_mono_on hθ1 hintθ1 hmajint hmaj
    have hval : (∫ y in θ..(1 : ℝ), (Real.sqrt 2) ^ q * y ^ (2 - q))
        = (Real.sqrt 2) ^ q * ((1 : ℝ) ^ (2 - q + 1) - θ ^ (2 - q + 1)) / (2 - q + 1) := by
      rw [intervalIntegral.integral_const_mul]
      rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < 2 - q))]
      ring
    have hval2 : (Real.sqrt 2) ^ q * ((1 : ℝ) ^ (2 - q + 1) - θ ^ (2 - q + 1)) / (2 - q + 1)
        = (Real.sqrt 2) ^ q * ((1 - θ ^ (2 - q + 1)) / (2 - q + 1)) := by
      rw [Real.one_rpow]
      ring
    rw [hval, hval2] at hmono
    refine hmono.trans ?_
    have hpos : (0 : ℝ) < 2 - q + 1 := by linarith
    have hθpow : 0 ≤ θ ^ (2 - q + 1) := Real.rpow_nonneg hθ0.le _
    have hfrac : (1 - θ ^ (2 - q + 1)) / (2 - q + 1) ≤ 1 / (2 - q + 1) := by
      apply div_le_div_of_nonneg_right _ hpos.le
      linarith
    calc (Real.sqrt 2) ^ q * ((1 - θ ^ (2 - q + 1)) / (2 - q + 1))
        ≤ (Real.sqrt 2) ^ q * (1 / (2 - q + 1)) :=
          mul_le_mul_of_nonneg_left hfrac (Real.rpow_nonneg (Real.sqrt_nonneg 2) q)
      _ = (Real.sqrt 2) ^ q / (3 - q) := by
          rw [mul_one_div]
          congr 1
          ring
  rw [hsplit]
  linarith [hfirst, hsecond]

end RieszChaos
