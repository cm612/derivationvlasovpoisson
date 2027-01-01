module

public import VPFPChaos.Tracking.A3.OscillationBall
public import VPFPChaos.Tracking.A3.Polar
public import VPFPChaos.Tracking.A3.MaximalLp
public import VPFPChaos.Tracking.A3.RieszMax
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Group.Measure

/-!
# A3 support: maximal-gradient oscillation inequality

We prove that for a `C¹` function `f` on `ℝ³`,
`|f x - f y| ≤ C |x-y| (M |∇f|(x) + M |∇f|(y))`,
where `M` is the centred Hardy–Littlewood maximal function of `Maximal.lean`.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A3

open CoulombCutoff MeasureTheory Set Metric
open scoped NNReal ENNReal Pointwise Topology

/-- Average oscillation over a ball centered at `x0`, measured at a point `a` of the ball,
is controlled by `R M|∇f|(a)`. -/
lemma trkA3_ball_avg_oscillation_le_M {f : Pos → ℝ} (hf : ContDiff ℝ 1 f)
    (x0 a : Pos) {R : ℝ} (hR : 0 < R) (ha : a ∈ closedBall x0 R) :
    (volume (closedBall x0 R))⁻¹ *
        (∫⁻ z in closedBall x0 R, ENNReal.ofReal |f a - f z|)
      ≤ ENNReal.ofReal ((1024 / 3) * R) *
        trkA3_M (fun z : Pos => ENNReal.ofReal ‖fderiv ℝ f z‖) a := by
  classical
  let B : Set Pos := closedBall x0 R
  have hBmeas : MeasurableSet B := measurableSet_closedBall
  let g : Pos → ℝ≥0∞ := fun z => ENNReal.ofReal ‖fderiv ℝ f z‖
  have hcont_fderiv : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have hgmeas : Measurable g := ENNReal.measurable_ofReal.comp hcont_fderiv.norm.measurable
  let c : ℝ := Real.pi * 4 / 3
  have hcpos : 0 < c := by dsimp [c]; positivity
  have hpoin := trkA3_ball_poincare hf x0 a hR ha
  have hrewrite : (∫⁻ z in B, ENNReal.ofReal (‖fderiv ℝ f z‖ / ‖z - a‖ ^ 2)) =
      ∫⁻ z in B, g z * ENNReal.ofReal (‖z - a‖ ^ (-(2 : ℝ))) := by
    refine setLIntegral_congr_fun hBmeas fun z hz => ?_
    have hpow : ‖z - a‖ ^ (-(2 : ℝ)) = (‖z - a‖ ^ 2)⁻¹ := by
      rw [Real.rpow_neg (norm_nonneg _)]
      norm_num
    have hreal : ‖fderiv ℝ f z‖ / ‖z - a‖ ^ 2 =
        ‖fderiv ℝ f z‖ * ‖z - a‖ ^ (-(2 : ℝ)) := by
      rw [hpow, div_eq_mul_inv]
    calc ENNReal.ofReal (‖fderiv ℝ f z‖ / ‖z - a‖ ^ 2)
        = ENNReal.ofReal (‖fderiv ℝ f z‖ * ‖z - a‖ ^ (-(2 : ℝ))) := by rw [hreal]
      _ = ENNReal.ofReal ‖fderiv ℝ f z‖ * ENNReal.ofReal (‖z - a‖ ^ (-(2 : ℝ))) := by
          rw [ENNReal.ofReal_mul (norm_nonneg _)]
      _ = g z * ENNReal.ofReal (‖z - a‖ ^ (-(2 : ℝ))) := rfl
  have hBallSub : B ⊆ closedBall a (2 * R) := by
    intro z hz
    have hz' : z ∈ closedBall x0 R := by simpa [B] using hz
    have hzx0 : ‖z - x0‖ ≤ R := by
      simpa [mem_closedBall, dist_eq_norm] using hz'
    have hax0 : ‖a - x0‖ ≤ R := by
      simpa [mem_closedBall, dist_eq_norm] using ha
    have hx0a : ‖x0 - a‖ ≤ R := by simpa [norm_sub_rev] using hax0
    have htri : ‖z - a‖ ≤ ‖z - x0‖ + ‖x0 - a‖ := by
      have := norm_add_le (z - x0) (x0 - a)
      rwa [show (z - x0) + (x0 - a) = z - a by abel] at this
    simp only [mem_closedBall, dist_eq_norm]
    linarith
  have hriesz : (∫⁻ z in B, g z * ENNReal.ofReal (‖z - a‖ ^ (-(2 : ℝ))))
      ≤ ENNReal.ofReal (64 * c * (2 * R)) * trkA3_M g a := by
    have h1 : (∫⁻ z in B, g z * ENNReal.ofReal (‖z - a‖ ^ (-(2 : ℝ))))
        = ∫⁻ z in B, ENNReal.ofReal (‖z - a‖ ^ (-(2 : ℝ))) * g z := by
      refine setLIntegral_congr_fun hBmeas fun z hz => mul_comm _ _
    rw [h1]
    have h2 : (∫⁻ z in B, ENNReal.ofReal (‖z - a‖ ^ (-(2 : ℝ))) * g z)
        ≤ ∫⁻ z in closedBall a (2 * R), ENNReal.ofReal (‖z - a‖ ^ (-(2 : ℝ))) * g z :=
      lintegral_mono_set hBallSub
    have h3 := trkA3_riesz_max_bound hgmeas a (by linarith : 0 < 2 * R)
    have h4 : ENNReal.ofReal (64 * (Real.pi * 4 / 3) * (2 * R)) =
        ENNReal.ofReal (64 * c * (2 * R)) := by rfl
    exact h2.trans (by rwa [h4] at h3)
  -- volume of `B`
  have hV : volume B = ENNReal.ofReal (R ^ 3 * c) := by
    dsimp [B, c]
    rw [EuclideanSpace.volume_closedBall_fin_three x0 R]
    rw [show (ENNReal.ofReal R) ^ 3 = ENNReal.ofReal (R ^ 3) from
      (ENNReal.ofReal_pow hR.le 3).symm]
    rw [← ENNReal.ofReal_mul (by positivity)]
  have hVpos : 0 < R ^ 3 * c := by positivity
  have hVne0 : volume B ≠ 0 := by rw [hV]; exact ENNReal.ofReal_ne_zero_iff.mpr hVpos
  have hVtop : volume B ≠ ⊤ := by rw [hV]; exact ENNReal.ofReal_ne_top
  -- compare constants
  have hconst_eq : ENNReal.ofReal ((2 * R) ^ 3 / 3) *
        ENNReal.ofReal (64 * c * (2 * R)) =
      volume B * ENNReal.ofReal ((1024 / 3) * R) := by
    rw [hV]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [c]
    field_simp
    ring
  have hmain : (∫⁻ z in B, ENNReal.ofReal |f a - f z|)
      ≤ volume B * (ENNReal.ofReal ((1024 / 3) * R) * trkA3_M g a) := by
    calc (∫⁻ z in B, ENNReal.ofReal |f a - f z|)
        ≤ ENNReal.ofReal ((2 * R) ^ 3 / 3) *
            ∫⁻ z in B, ENNReal.ofReal (‖fderiv ℝ f z‖ / ‖z - a‖ ^ 2) := by
          simpa [B] using hpoin
      _ = ENNReal.ofReal ((2 * R) ^ 3 / 3) *
            ∫⁻ z in B, g z * ENNReal.ofReal (‖z - a‖ ^ (-(2 : ℝ))) := by rw [hrewrite]
      _ ≤ ENNReal.ofReal ((2 * R) ^ 3 / 3) *
            (ENNReal.ofReal (64 * c * (2 * R)) * trkA3_M g a) :=
          mul_le_mul_of_nonneg_left hriesz bot_le
      _ = (ENNReal.ofReal ((2 * R) ^ 3 / 3) * ENNReal.ofReal (64 * c * (2 * R))) *
            trkA3_M g a := by rw [← mul_assoc]
      _ = (volume B * ENNReal.ofReal ((1024 / 3) * R)) * trkA3_M g a := by rw [hconst_eq]
      _ = volume B * (ENNReal.ofReal ((1024 / 3) * R) * trkA3_M g a) := by rw [mul_assoc]
  calc (volume (closedBall x0 R))⁻¹ *
        (∫⁻ z in closedBall x0 R, ENNReal.ofReal |f a - f z|)
      ≤ (volume B)⁻¹ * (volume B * (ENNReal.ofReal ((1024 / 3) * R) * trkA3_M g a)) := by
        refine mul_le_mul_of_nonneg_left ?_ bot_le
        simpa [B] using hmain
    _ = ENNReal.ofReal ((1024 / 3) * R) * trkA3_M g a := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hVne0 hVtop, one_mul]


/-- Maximal-gradient oscillation inequality: `|f x - f y|` is bounded by `|x-y|` times the
sum of the centred maximal functions of `|∇f|` at `x` and `y`. -/
theorem trkA3_oscillation {f : Pos → ℝ} (hf : ContDiff ℝ 1 f) (x y : Pos) :
    ENNReal.ofReal |f x - f y| ≤
      ENNReal.ofReal (1024 / 3) * ENNReal.ofReal ‖x - y‖ *
        (trkA3_M (fun z : Pos => ENNReal.ofReal ‖fderiv ℝ f z‖) x +
         trkA3_M (fun z : Pos => ENNReal.ofReal ‖fderiv ℝ f z‖) y) := by
  classical
  by_cases hxy : x = y
  · subst y
    simp
  let r : ℝ := ‖x - y‖
  have hr : 0 < r := by
    dsimp [r]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  let B : Set Pos := closedBall x r
  have hBmeas : MeasurableSet B := measurableSet_closedBall
  have hxmem : x ∈ B := mem_closedBall_self hr.le
  have hymem : y ∈ B := by
    simp only [B, mem_closedBall, dist_eq_norm]
    dsimp [r]
    rw [norm_sub_rev]
  let g : Pos → ℝ≥0∞ := fun z => ENNReal.ofReal ‖fderiv ℝ f z‖
  have hcont_fderiv : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have hgmeas : Measurable g := ENNReal.measurable_ofReal.comp hcont_fderiv.norm.measurable
  have havgx := trkA3_ball_avg_oscillation_le_M hf x x hr hxmem
  have havgy := trkA3_ball_avg_oscillation_le_M hf x y hr hymem
  let c : ℝ := Real.pi * 4 / 3
  have hcpos : 0 < c := by dsimp [c]; positivity
  have hV : volume B = ENNReal.ofReal (r ^ 3 * c) := by
    dsimp [B, c]
    rw [EuclideanSpace.volume_closedBall_fin_three x r]
    rw [show (ENNReal.ofReal r) ^ 3 = ENNReal.ofReal (r ^ 3) from
      (ENNReal.ofReal_pow hr.le 3).symm]
    rw [← ENNReal.ofReal_mul (by positivity)]
  have hVpos : 0 < r ^ 3 * c := by positivity
  have hVne0 : volume B ≠ 0 := by rw [hV]; exact ENNReal.ofReal_ne_zero_iff.mpr hVpos
  have hVtop : volume B ≠ ⊤ := by rw [hV]; exact ENNReal.ofReal_ne_top
  -- measurability of the two oscillation integrands
  have hAx_meas : Measurable (fun z : Pos => ENNReal.ofReal |f x - f z|) := by
    have hcont : Continuous (fun z : Pos => |f x - f z|) :=
      (continuous_const.sub hf.continuous).abs
    exact ENNReal.measurable_ofReal.comp hcont.measurable
  have hAy_meas : Measurable (fun z : Pos => ENNReal.ofReal |f y - f z|) := by
    have hcont : Continuous (fun z : Pos => |f y - f z|) :=
      (continuous_const.sub hf.continuous).abs
    exact ENNReal.measurable_ofReal.comp hcont.measurable
  -- pointwise triangle inequality integrated over the ball
  have htri_int : volume B * ENNReal.ofReal |f x - f y| ≤
      (∫⁻ z in B, ENNReal.ofReal |f x - f z|) +
        ∫⁻ z in B, ENNReal.ofReal |f y - f z| := by
    have hconst : volume B * ENNReal.ofReal |f x - f y| =
        ∫⁻ z in B, ENNReal.ofReal |f x - f y| := by
      rw [setLIntegral_const]
      exact mul_comm _ _
    rw [hconst]
    have htri_pt : ∀ z : Pos, ENNReal.ofReal |f x - f y| ≤
        ENNReal.ofReal |f x - f z| + ENNReal.ofReal |f y - f z| := by
      intro z
      have hreal : |f x - f y| ≤ |f x - f z| + |f y - f z| := by
        have h1 : |f x - f y| = |(f x - f z) + (f z - f y)| := by
          congr 1
          ring
        rw [h1]
        have h2 := abs_add_le (f x - f z) (f z - f y)
        simpa [abs_sub_comm] using h2
      calc ENNReal.ofReal |f x - f y|
          ≤ ENNReal.ofReal (|f x - f z| + |f y - f z|) := ENNReal.ofReal_le_ofReal hreal
        _ = ENNReal.ofReal |f x - f z| + ENNReal.ofReal |f y - f z| :=
            ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
    have hmono := lintegral_mono (μ := (volume : Measure Pos).restrict B) htri_pt
    have hsplit : (∫⁻ z in B,
          (ENNReal.ofReal |f x - f z| + ENNReal.ofReal |f y - f z|))
        = (∫⁻ z in B, ENNReal.ofReal |f x - f z|) +
          ∫⁻ z in B, ENNReal.ofReal |f y - f z| := by
      simpa [Pi.add_apply] using
        lintegral_add_left (μ := (volume : Measure Pos).restrict B) hAx_meas
          (g := fun z => ENNReal.ofReal |f y - f z|)
    rw [hsplit] at hmono
    exact hmono
  -- average and combine
  have hcombine : ENNReal.ofReal |f x - f y| ≤
      ENNReal.ofReal ((1024 / 3) * r) * trkA3_M g x +
        ENNReal.ofReal ((1024 / 3) * r) * trkA3_M g y := by
    have h1 : ENNReal.ofReal |f x - f y| =
        (volume B)⁻¹ * (volume B * ENNReal.ofReal |f x - f y|) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hVne0 hVtop, one_mul]
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_left htri_int (bot_le : (0 : ℝ≥0∞) ≤ (volume B)⁻¹)
    refine h2.trans ?_
    rw [mul_add]
    have hx' := havgx
    have hy' := havgy
    exact add_le_add hx' hy'
  calc ENNReal.ofReal |f x - f y|
      ≤ ENNReal.ofReal ((1024 / 3) * r) * trkA3_M g x +
          ENNReal.ofReal ((1024 / 3) * r) * trkA3_M g y := hcombine
    _ = ENNReal.ofReal ((1024 / 3) * r) * (trkA3_M g x + trkA3_M g y) := by
        rw [mul_add]
    _ = ENNReal.ofReal (1024 / 3) * ENNReal.ofReal r *
          (trkA3_M g x + trkA3_M g y) := by
        rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1024 / 3)]
    _ = ENNReal.ofReal (1024 / 3) * ENNReal.ofReal ‖x - y‖ *
          (trkA3_M (fun z : Pos => ENNReal.ofReal ‖fderiv ℝ f z‖) x +
           trkA3_M (fun z : Pos => ENNReal.ofReal ‖fderiv ℝ f z‖) y) := rfl


end VPFPChaos.Tracking.A3
