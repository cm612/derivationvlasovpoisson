module

public import VPFPChaos.Limit.TransBound

/-!
# Group R, part 2: Lipschitz bound for the field (blueprint `LIMIT.md`, R2)

Lipschitz estimate `‖E_t(x) - E_t(y)‖ ≤ C t^{-9/512} ‖x - y‖` for the field of the solution.
The kernel is split at scale `r = t^{3/2}/8` into a near part (`L^256` estimate with translated
density) and a far part (mean value inequality for `∇K` with a Lipschitz cut-off).
This file starts with the geometric and kernel lemmas.
-/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

/-- The distance to the periods is nonnegative. -/
theorem dper_nonneg_lp (G : Geometry) (z : Pos) : 0 ≤ dper G z := Metric.infDist_nonneg

/-- The distance to the periods is `1`-Lipschitz. -/
theorem dper_lip (G : Geometry) (a b : Pos) : |dper G a - dper G b| ≤ ‖a - b‖ := by
  unfold dper
  rw [← dist_eq_norm, abs_sub_le_iff]
  constructor
  · linarith [Metric.infDist_le_infDist_add_dist (x := a) (y := b) (s := G.periods)]
  · linarith [Metric.infDist_le_infDist_add_dist (x := b) (y := a) (s := G.periods), dist_comm a b]

/-- The distance to the periods vanishes on the periods. -/
theorem dper_zero_of_mem (G : Geometry) {z : Pos} (hz : z ∈ G.periods) : dper G z = 0 :=
  Metric.infDist_zero_of_mem hz

/-- Mean value bound for the kernel on the ball of radius `dper z / 2` around `z`. -/
theorem K_diff_ball (I : Interaction) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (z ξ : Pos),
    2 * ‖ξ‖ ≤ dper I.geom z → 0 < dper I.geom z →
    ‖I.K (z + ξ) - I.K z‖ ≤ C * ‖ξ‖ * dper I.geom z ^ (-3 : ℝ) := by
  obtain ⟨CK, hCK0, hKb⟩ := kernel_bounds I
  refine ⟨8 * CK, by linarith, fun z ξ hξ hd => ?_⟩
  have hball : ∀ w ∈ Metric.closedBall z (dper I.geom z / 2),
      dper I.geom z / 2 ≤ dper I.geom w := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have h1 := abs_le.mp (dper_lip I.geom z w)
    have h3 : ‖z - w‖ = ‖w - z‖ := norm_sub_rev z w
    linarith [h1.1, h1.2]
  have hbpos : ∀ w ∈ Metric.closedBall z (dper I.geom z / 2), w ∉ I.geom.periods := by
    intro w hw hwp
    have h0 := dper_zero_of_mem I.geom hwp
    have := hball w hw
    linarith
  have hdiff : ∀ w ∈ Metric.closedBall z (dper I.geom z / 2), DifferentiableAt ℝ I.K w :=
    fun w hw => kernel_differentiableAt I (hbpos w hw)
  have h8 : (2 : ℝ) ^ (-3 : ℝ) = 8⁻¹ := by
    rw [Real.rpow_neg (by norm_num)]
    norm_num
  have hbound : ∀ w ∈ Metric.closedBall z (dper I.geom z / 2),
      ‖fderiv ℝ I.K w‖ ≤ 8 * CK * dper I.geom z ^ (-3 : ℝ) := by
    intro w hw
    have hw0 : 0 < dper I.geom z / 2 := by linarith
    have hpow : dper I.geom w ^ (-3 : ℝ) ≤ (dper I.geom z / 2) ^ (-3 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hw0 (hball w hw) (by norm_num)
    have e8 : (dper I.geom z / 2) ^ (-3 : ℝ) = 8 * dper I.geom z ^ (-3 : ℝ) := by
      rw [Real.div_rpow hd.le (by norm_num), h8]
      ring
    have hfd := (hKb w (hbpos w hw)).2
    calc ‖fderiv ℝ I.K w‖ ≤ CK * dper I.geom w ^ (-3 : ℝ) := hfd
      _ ≤ CK * (dper I.geom z / 2) ^ (-3 : ℝ) := mul_le_mul_of_nonneg_left hpow hCK0
      _ = 8 * CK * dper I.geom z ^ (-3 : ℝ) := by rw [e8]; ring
  have hmem : z + ξ ∈ Metric.closedBall z (dper I.geom z / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    linarith
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (f := I.K)
    (s := Metric.closedBall z (dper I.geom z / 2)) (x := z) (y := z + ξ)
    (C := 8 * CK * dper I.geom z ^ (-3 : ℝ)) hdiff hbound (convex_closedBall _ _)
    (Metric.mem_closedBall_self (by linarith)) hmem
  rw [add_sub_cancel_left] at hmv
  calc ‖I.K (z + ξ) - I.K z‖ ≤ 8 * CK * dper I.geom z ^ (-3 : ℝ) * ‖ξ‖ := hmv
    _ = 8 * CK * ‖ξ‖ * dper I.geom z ^ (-3 : ℝ) := by ring

/-- The clamped Lipschitz cut-off at scale `r`: `0` for `dper ≤ r`, `1` for `dper ≥ 2 r`. -/
noncomputable def cutG (G : Geometry) (r : ℝ) (z : Pos) : ℝ :=
  min 1 (max 0 (dper G z / r - 1))

/-- The clamp `s ↦ min 1 (max 0 s)` is `1`-Lipschitz. -/
theorem clamp_abs_sub_le (a b : ℝ) : |min 1 (max 0 a) - min 1 (max 0 b)| ≤ |a - b| := by
  rw [abs_le]
  constructor <;> rcases le_total a b with hab | hab <;>
    simp only [max_def, min_def] <;> split_ifs <;>
    first
    | (rw [abs_of_nonneg (by linarith)] at *; linarith [abs_nonneg (a - b), le_abs_self (a - b),
        neg_abs_le (a - b)])
    | (linarith [abs_nonneg (a - b), le_abs_self (a - b), neg_abs_le (a - b)])

theorem cutG_nonneg (G : Geometry) (r : ℝ) (z : Pos) : 0 ≤ cutG G r z :=
  le_min zero_le_one (le_max_left _ _)

theorem cutG_le_one (G : Geometry) (r : ℝ) (z : Pos) : cutG G r z ≤ 1 :=
  min_le_left _ _

theorem cutG_eq_zero (G : Geometry) {r : ℝ} (hr : 0 < r) {z : Pos} (hd : dper G z ≤ r) :
    cutG G r z = 0 := by
  have h1 : dper G z / r - 1 ≤ 0 := by
    have : dper G z / r ≤ 1 := by rw [div_le_one hr]; exact hd
    linarith
  unfold cutG
  rw [max_eq_left h1, min_eq_right zero_le_one]

theorem cutG_eq_one (G : Geometry) {r : ℝ} (hr : 0 < r) {z : Pos} (hd : 2 * r ≤ dper G z) :
    cutG G r z = 1 := by
  have h1 : 1 ≤ dper G z / r - 1 := by
    have : 2 ≤ dper G z / r := by rw [le_div_iff₀ hr]; linarith
    linarith
  unfold cutG
  rw [max_eq_right (le_trans zero_le_one h1), min_eq_left h1]

theorem cutG_lip (G : Geometry) {r : ℝ} (hr : 0 < r) (a b : Pos) :
    |cutG G r a - cutG G r b| ≤ ‖a - b‖ / r := by
  unfold cutG
  refine (clamp_abs_sub_le _ _).trans ?_
  have h := dper_lip G a b
  have e : dper G a / r - 1 - (dper G b / r - 1) = (dper G a - dper G b) / r := by ring
  rw [e, abs_div, abs_of_pos hr]
  exact div_le_div_of_nonneg_right h hr.le

/-- Pointwise bound for the far kernel `cutG · K`: the difference at `z + ξ` and `z` is controlled by
`‖ξ‖` times `d^{-3}` on `{r/2 ≤ d}` plus `r^{-1} d^{-2}` on `{d < 9r/4}`, with `d = dper z`. -/
theorem far_diff_bound (I : Interaction) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℝ), 0 < r → ∀ (z ξ : Pos),
    4 * ‖ξ‖ ≤ r →
    ‖cutG I.geom r (z + ξ) • I.K (z + ξ) - cutG I.geom r z • I.K z‖ ≤
      ‖ξ‖ * (C * (if r / 2 ≤ dper I.geom z then dper I.geom z ^ (-3 : ℝ) else 0)
        + C / r * (if dper I.geom z < 9 * r / 4 then dper I.geom z ^ (-2 : ℝ) else 0)) := by
  obtain ⟨CK, hCK0, hKb⟩ := kernel_bounds I
  obtain ⟨CD, hCD0, hD⟩ := K_diff_ball I
  refine ⟨CD + CK, by linarith, fun r hr z ξ hξ => ?_⟩
  have hξ0 : 0 ≤ ‖ξ‖ := norm_nonneg _
  have hdnn : ∀ w : Pos, 0 ≤ dper I.geom w := fun w => Metric.infDist_nonneg
  have hg1n : 0 ≤ cutG I.geom r (z + ξ) := cutG_nonneg _ _ _
  have hg1le : cutG I.geom r (z + ξ) ≤ 1 := cutG_le_one _ _ _
  have hdz : |dper I.geom (z + ξ) - dper I.geom z| ≤ ‖ξ‖ := by
    have := dper_lip I.geom (z + ξ) z
    rwa [add_sub_cancel_left] at this
  have hsplit : cutG I.geom r (z + ξ) • I.K (z + ξ) - cutG I.geom r z • I.K z
      = cutG I.geom r (z + ξ) • (I.K (z + ξ) - I.K z)
        + (cutG I.geom r (z + ξ) - cutG I.geom r z) • I.K z := by
    rw [smul_sub, sub_smul]; abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hg1n]
  have T1 : cutG I.geom r (z + ξ) * ‖I.K (z + ξ) - I.K z‖ ≤
      ‖ξ‖ * ((CD + CK) * (if r / 2 ≤ dper I.geom z then dper I.geom z ^ (-3 : ℝ) else 0)) := by
    by_cases hc : r / 2 ≤ dper I.geom z
    · rw [if_pos hc]
      have hdpos : 0 < dper I.geom z := by linarith
      have h2 : 2 * ‖ξ‖ ≤ dper I.geom z := by linarith
      have hK := hD z ξ h2 hdpos
      calc cutG I.geom r (z + ξ) * ‖I.K (z + ξ) - I.K z‖
          ≤ 1 * ‖I.K (z + ξ) - I.K z‖ := mul_le_mul_of_nonneg_right hg1le (norm_nonneg _)
        _ ≤ CD * ‖ξ‖ * dper I.geom z ^ (-3 : ℝ) := by rw [one_mul]; exact hK
        _ ≤ (CD + CK) * ‖ξ‖ * dper I.geom z ^ (-3 : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (hdnn z) _)
            exact mul_le_mul_of_nonneg_right (by linarith) hξ0
        _ = ‖ξ‖ * ((CD + CK) * dper I.geom z ^ (-3 : ℝ)) := by ring
    · have hle : dper I.geom (z + ξ) ≤ r := by
        linarith [(abs_le.mp hdz).2, not_le.mp hc]
      rw [if_neg hc, cutG_eq_zero I.geom hr hle]
      simp
  have T2 : |cutG I.geom r (z + ξ) - cutG I.geom r z| * ‖I.K z‖ ≤
      ‖ξ‖ * ((CD + CK) / r * (if dper I.geom z < 9 * r / 4 then dper I.geom z ^ (-2 : ℝ) else 0)) := by
    by_cases hc : dper I.geom z < 9 * r / 4
    · rw [if_pos hc]
      rcases (hdnn z).eq_or_lt with hd0 | hdpos
      · have hg0z : cutG I.geom r z = 0 := cutG_eq_zero I.geom hr (by rw [← hd0]; exact hr.le)
        have hg1z : cutG I.geom r (z + ξ) = 0 :=
          cutG_eq_zero I.geom hr (by linarith [(abs_le.mp hdz).2])
        rw [hg1z, hg0z, sub_zero, abs_zero, zero_mul]
        exact mul_nonneg hξ0 (mul_nonneg (div_nonneg (by linarith) hr.le)
          (Real.rpow_nonneg (hdnn z) _))
      · have hnot : z ∉ I.geom.periods := by
          intro hz
          have := dper_zero_of_mem I.geom hz
          linarith
        have hKz : ‖I.K z‖ ≤ CK * dper I.geom z ^ (-2 : ℝ) := (hKb z hnot).1
        have hlip : |cutG I.geom r (z + ξ) - cutG I.geom r z| ≤ ‖ξ‖ / r := by
          have := cutG_lip I.geom hr (z + ξ) z
          rwa [add_sub_cancel_left] at this
        have hKle : CK * dper I.geom z ^ (-2 : ℝ) ≤ (CD + CK) * dper I.geom z ^ (-2 : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (hdnn z) _)
        calc |cutG I.geom r (z + ξ) - cutG I.geom r z| * ‖I.K z‖
            ≤ (‖ξ‖ / r) * ((CD + CK) * dper I.geom z ^ (-2 : ℝ)) :=
              mul_le_mul hlip (hKz.trans hKle) (norm_nonneg _) (div_nonneg hξ0 hr.le)
          _ = ‖ξ‖ * ((CD + CK) / r * dper I.geom z ^ (-2 : ℝ)) := by ring
    · have hd1 : 2 * r ≤ dper I.geom z := by linarith [not_lt.mp hc]
      have hd2 : 2 * r ≤ dper I.geom (z + ξ) := by linarith [(abs_le.mp hdz).1]
      rw [if_neg hc, cutG_eq_one I.geom hr hd1, cutG_eq_one I.geom hr hd2, sub_self, abs_zero,
        zero_mul]
      simp
  exact (add_le_add T1 T2).trans (le_of_eq (by ring))

/-- The set `{y | dper (x - y) < R}` is measurable. -/
theorem measurableSet_dper_lt (G : Geometry) (x : Pos) (R : ℝ) :
    MeasurableSet {y : Pos | dper G (x - y) < R} := by
  have hc : Continuous fun y : Pos => dper G (x - y) :=
    (Metric.continuous_infDist_pt G.periods).comp (continuous_const.sub continuous_id)
  exact measurableSet_lt hc.measurable measurable_const

/-- The torus cell lies in the ball of radius `2`. -/
theorem norm_le_two_of_cell_torus {x : Pos} (hx : x ∈ Geometry.cell Geometry.torus) :
    ‖x‖ ≤ 2 := by
  have hx' : ∀ i, 0 ≤ x i ∧ x i < 1 := hx
  rw [EuclideanSpace.norm_eq]
  have h : ∑ i, ‖x i‖ ^ 2 ≤ 3 := by
    calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin 3, (1 : ℝ) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          have h1 : ‖x i‖ ≤ 1 := by
            rw [Real.norm_eq_abs, abs_of_nonneg (hx' i).1]
            exact (hx' i).2.le
          have h0 : 0 ≤ ‖x i‖ := norm_nonneg _
          nlinarith
      _ = 3 := by simp
  calc Real.sqrt (∑ i, ‖x i‖ ^ 2) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by linarith)
    _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Volume bound for the sublevel sets of the distance to the periods on the cell:
`vol {y ∈ cell | dper (x - y) < R} ≤ C_V R^3` for all `R > 0`, uniformly in `x`. -/
theorem vol_dper_lt (G : Geometry) : ∃ CV : ℝ, 0 ≤ CV ∧ ∀ (R : ℝ), 0 < R → ∀ x : Pos,
    (volume.restrict G.cell) {y : Pos | dper G (x - y) < R} ≤ ENNReal.ofReal (CV * R ^ 3) := by
  set c0 : ℝ := (volume (Metric.closedBall (0 : Pos) 2)).toReal with hc0
  have hc0nn : 0 ≤ c0 := ENNReal.toReal_nonneg
  refine ⟨4 * Real.pi / 3 + 8 * c0, by positivity, fun R hR x => ?_⟩
  have hS := measurableSet_dper_lt G x R
  have hR3 : 0 < R ^ 3 := by positivity
  have hpi3 : 0 ≤ 4 * Real.pi / 3 * R ^ 3 := by positivity
  -- exact volume `4 π R^3 / 3` of the sublevel set, from an integral identity
  have exact_case : ∀ (μS : ENNReal), μS.toReal = 4 * Real.pi * R ^ 3 / 3 →
      μS ≤ ENNReal.ofReal ((4 * Real.pi / 3 + 8 * c0) * R ^ 3) := by
    intro μS h1
    have hpos : 0 < 4 * Real.pi * R ^ 3 / 3 := by positivity
    have hfin : μS ≠ ⊤ := by
      intro h
      rw [h, ENNReal.toReal_top] at h1
      linarith
    rw [← ENNReal.ofReal_toReal hfin, h1]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [mul_nonneg hc0nn hR3.le]
  have hpow : 4 * Real.pi * R ^ (3 - 0 : ℝ) / (3 - 0) = 4 * Real.pi * R ^ 3 / 3 := by
    rw [sub_zero, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rcases (show G = .whole ∨ G = .torus by cases G <;> simp) with hG | hG
  · subst hG
    have key : ∫ y in Geometry.cell Geometry.whole,
        truncPow Geometry.whole 0 R (x - y) = 4 * Real.pi * R ^ (3 - 0 : ℝ) / (3 - 0) :=
      integral_truncPow_whole (by norm_num) hR x
    have hind : (fun y : Pos => truncPow Geometry.whole 0 R (x - y)) =
        {y : Pos | dper Geometry.whole (x - y) < R}.indicator (1 : Pos → ℝ) := by
      funext y
      by_cases hy : dper Geometry.whole (x - y) < R
      · simp [truncPow, hy, Set.indicator]
      · simp [truncPow, hy, Set.indicator]
    rw [hind, integral_indicator_one hS, measureReal_def] at key
    apply exact_case
    rw [key, hpow]
  · subst hG
    rcases le_or_gt R (1 / 2) with hR2 | hR2
    · have key := integral_dper_rpow_near Geometry.torus (s := 0) (r := R) (by norm_num) hR hR2 x
      have hind : (fun y : Pos => if dper Geometry.torus (x - y) < R then
            dper Geometry.torus (x - y) ^ (-(0 : ℝ)) else 0) =
          {y : Pos | dper Geometry.torus (x - y) < R}.indicator (1 : Pos → ℝ) := by
        funext y
        by_cases hy : dper Geometry.torus (x - y) < R
        · simp [hy, Set.indicator]
        · simp [hy, Set.indicator]
      rw [hind, integral_indicator_one hS, measureReal_def] at key
      apply exact_case
      rw [key, hpow]
    · have h1 : (volume.restrict Geometry.torus.cell) {y : Pos | dper Geometry.torus (x - y) < R}
          ≤ volume (Metric.closedBall (0 : Pos) 2) := by
        rw [Measure.restrict_apply hS]
        apply measure_mono
        intro y hy
        rw [mem_closedBall_zero_iff]
        exact norm_le_two_of_cell_torus hy.2
      have h2 : volume (Metric.closedBall (0 : Pos) 2) = ENNReal.ofReal c0 := by
        rw [hc0, ENNReal.ofReal_toReal (measure_closedBall_lt_top).ne]
      have hR8 : (1 : ℝ) / 8 ≤ R ^ 3 := by
        have : (1 / 2 : ℝ) ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ (by norm_num) hR2.le 3
        norm_num at this
        linarith
      have h3 : c0 ≤ (4 * Real.pi / 3 + 8 * c0) * R ^ 3 := by
        have : (4 * Real.pi / 3 + 8 * c0) * R ^ 3 = 4 * Real.pi / 3 * R ^ 3 + 8 * c0 * R ^ 3 := by
          ring
        nlinarith [mul_nonneg hc0nn hpi3]
      calc (volume.restrict Geometry.torus.cell) {y : Pos | dper Geometry.torus (x - y) < R}
          ≤ volume (Metric.closedBall (0 : Pos) 2) := h1
        _ = ENNReal.ofReal c0 := h2
        _ ≤ ENNReal.ofReal ((4 * Real.pi / 3 + 8 * c0) * R ^ 3) := ENNReal.ofReal_le_ofReal h3

/-- The real identity behind the dyadic sum: `(a 2^k)^{-s} · C (a 2^{k+1})^3 = 8 C a^{3-s} q^k`
with `q = 2^{3-s}`. -/
theorem dyadic_identity {a s CV : ℝ} (ha : 0 < a) (k : ℕ) :
    (a * (2 : ℝ) ^ k) ^ (-s) * (CV * (a * (2 : ℝ) ^ (k + 1)) ^ 3)
      = 8 * CV * a ^ (3 - s) * ((2 : ℝ) ^ (3 - s)) ^ k := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hA : (a * (2 : ℝ) ^ k) ^ (-s) = a ^ (-s) * ((2 : ℝ) ^ (-s)) ^ k := by
    rw [Real.mul_rpow ha.le (by positivity), ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul h2.le,
      mul_comm (k : ℝ) (-s), Real.rpow_mul h2.le, Real.rpow_natCast]
  have hq : (2 : ℝ) ^ (3 - s) = (2 : ℝ) ^ (-s) * 8 := by
    rw [show (3 - s) = -s + 3 by ring, Real.rpow_add h2]
    congr 1
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have ha3 : a ^ (3 - s) = a ^ (-s) * a ^ 3 := by
    rw [show (3 - s) = -s + 3 by ring, Real.rpow_add ha, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have h8k : ((2 : ℝ) ^ k) ^ 3 = 8 ^ k := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hk : ((2 : ℝ) ^ (k + 1)) ^ 3 = 8 * 8 ^ k := by
    rw [show ((2 : ℝ) ^ (k + 1)) = 2 ^ k * 2 from pow_succ 2 k, mul_pow, h8k]
    ring
  rw [hA, mul_pow, hk, ha3, hq, mul_pow]
  ring

/-- Dyadic tail bound: `∫_cell d^{-s} 1_{d ≥ a} ≤ C a^{3-s}` for `s > 3`, uniformly in `x` and `a`. -/
theorem tail_dyadic (G : Geometry) {s : ℝ} (hs : 3 < s) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℝ), 0 < a →
    ∀ x : Pos, ∫⁻ y in G.cell,
      ENNReal.ofReal (if a ≤ dper G (x - y) then dper G (x - y) ^ (-s) else 0)
        ≤ ENNReal.ofReal (C * a ^ (3 - s)) := by
  obtain ⟨CV, hCV0, hV⟩ := vol_dper_lt G
  set q : ℝ := (2 : ℝ) ^ (3 - s) with hqdef
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine ⟨8 * CV / (1 - q), div_nonneg (mul_nonneg (by norm_num) hCV0) (by linarith),
    fun a ha x => ?_⟩
  set D : ℝ := 8 * CV * a ^ (3 - s) with hD
  have hD0 : 0 ≤ D :=
    mul_nonneg (mul_nonneg (by norm_num) hCV0) (Real.rpow_nonneg ha.le _)
  set S : ℕ → Set Pos := fun k => {y : Pos | dper G (x - y) < a * 2 ^ (k + 1)} with hS_def
  have hSm : ∀ k, MeasurableSet (S k) := fun k => measurableSet_dper_lt G x _
  set T : ℕ → Pos → ENNReal := fun k y =>
    ENNReal.ofReal ((a * 2 ^ k) ^ (-s)) * (S k).indicator 1 y with hT_def
  have hTm : ∀ k, Measurable (T k) := fun k =>
    measurable_const.mul (measurable_one.indicator (hSm k))
  -- pointwise domination of the integrand by the dyadic series
  have hpt : ∀ y : Pos,
      ENNReal.ofReal (if a ≤ dper G (x - y) then dper G (x - y) ^ (-s) else 0) ≤ ∑' k, T k y := by
    intro y
    by_cases hd : a ≤ dper G (x - y)
    · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (dper G (x - y) / a) (by norm_num : (1 : ℝ) < 2)
      have hex : ∃ k : ℕ, dper G (x - y) < a * 2 ^ (k + 1) := by
        refine ⟨n, ?_⟩
        rw [div_lt_iff₀ ha] at hn
        have h1 : dper G (x - y) < a * 2 ^ n := by linarith
        have h2 : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
        exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left h2 ha.le)
      obtain ⟨k0, hk0, hmin⟩ : ∃ k : ℕ, dper G (x - y) < a * 2 ^ (k + 1) ∧
          ∀ m < k, ¬ dper G (x - y) < a * 2 ^ (m + 1) :=
        ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
      have hlow : a * 2 ^ k0 ≤ dper G (x - y) := by
        cases k0 with
        | zero => simp only [pow_zero, mul_one]; exact hd
        | succ m => exact not_lt.mp (hmin m (Nat.lt_succ_self m))
      have hpos : 0 < a * 2 ^ k0 := by positivity
      have hle : dper G (x - y) ^ (-s) ≤ (a * 2 ^ k0) ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos hpos hlow (by linarith)
      have hyS : y ∈ S k0 := hk0
      calc ENNReal.ofReal (if a ≤ dper G (x - y) then dper G (x - y) ^ (-s) else 0)
          = ENNReal.ofReal (dper G (x - y) ^ (-s)) := by rw [if_pos hd]
        _ ≤ ENNReal.ofReal ((a * 2 ^ k0) ^ (-s)) := ENNReal.ofReal_le_ofReal hle
        _ = T k0 y := by
            simp only [hT_def, Set.indicator_of_mem hyS, Pi.one_apply, mul_one]
        _ ≤ ∑' k, T k y := ENNReal.le_tsum (f := fun k => T k y) k0
    · rw [if_neg hd, ENNReal.ofReal_zero]
      exact zero_le
  -- each dyadic piece has integral at most `D q^k`
  have hterm : ∀ k : ℕ, ∫⁻ y in G.cell, T k y ≤ ENNReal.ofReal (D * q ^ k) := by
    intro k
    have hint : ∫⁻ y in G.cell, T k y
        = ENNReal.ofReal ((a * 2 ^ k) ^ (-s)) * (volume.restrict G.cell) (S k) := by
      simp only [hT_def]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator_one (hSm k)]
    rw [hint]
    have hR : 0 < a * 2 ^ (k + 1) := by positivity
    have hc0 : 0 ≤ (a * 2 ^ k) ^ (-s) := Real.rpow_nonneg (by positivity) _
    calc ENNReal.ofReal ((a * 2 ^ k) ^ (-s)) * (volume.restrict G.cell) (S k)
        ≤ ENNReal.ofReal ((a * 2 ^ k) ^ (-s)) * ENNReal.ofReal (CV * (a * 2 ^ (k + 1)) ^ 3) :=
          mul_le_mul_of_nonneg_left (hV _ hR x) zero_le
      _ = ENNReal.ofReal ((a * 2 ^ k) ^ (-s) * (CV * (a * 2 ^ (k + 1)) ^ 3)) := by
          rw [ENNReal.ofReal_mul hc0]
      _ = ENNReal.ofReal (D * q ^ k) := by
          rw [dyadic_identity ha k, hD, hqdef]
  have hsum : Summable (fun k : ℕ => D * q ^ k) :=
    (summable_geometric_of_lt_one hq0.le hq1).mul_left D
  calc ∫⁻ y in G.cell, ENNReal.ofReal (if a ≤ dper G (x - y) then dper G (x - y) ^ (-s) else 0)
      ≤ ∫⁻ y in G.cell, ∑' k, T k y := lintegral_mono hpt
    _ = ∑' k, ∫⁻ y in G.cell, T k y := lintegral_tsum (fun k => (hTm k).aemeasurable)
    _ ≤ ∑' k, ENNReal.ofReal (D * q ^ k) := ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (∑' k, D * q ^ k) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg hD0 (pow_nonneg hq0.le k)) hsum).symm
    _ = ENNReal.ofReal (8 * CV / (1 - q) * a ^ (3 - s)) := by
        congr 1
        rw [tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq1, hD]
        ring

/-- Hölder inequality on a measure space with exponents `256` and `256/255` (lintegral form). -/
theorem holder_256 {α : Type*} [MeasurableSpace α] (μ : Measure α) {f g : α → ENNReal}
    (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ a, (f * g) a ∂μ ≤ (∫⁻ a, f a ^ (256 : ℝ) ∂μ) ^ (1 / (256 : ℝ)) *
      (∫⁻ a, g a ^ (Real.conjExponent 256) ∂μ) ^ (1 / Real.conjExponent 256) :=
  ENNReal.lintegral_mul_le_Lp_mul_Lq μ (Real.HolderConjugate.conjExponent (by norm_num)) hf.aemeasurable hg.aemeasurable

/-- The singular integral with cut-off `R ≤ 1/2`, as a lintegral on the cell. -/
theorem sing_lintegral (G : Geometry) {s : ℝ} (hs : s < 3) {R : ℝ} (hR : 0 < R) (hR2 : R ≤ 1 / 2)
    (x : Pos) :
    ∫⁻ y in G.cell, ENNReal.ofReal (if dper G (x - y) < R then dper G (x - y) ^ (-s) else 0)
      = ENNReal.ofReal (4 * Real.pi * R ^ (3 - s) / (3 - s)) := by
  have key := integral_dper_rpow_near G hs hR hR2 x
  have hval : 0 < 4 * Real.pi * R ^ (3 - s) / (3 - s) := by
    have h3 : 0 < 3 - s := by linarith
    positivity
  set f : Pos → ℝ := fun y => if dper G (x - y) < R then dper G (x - y) ^ (-s) else 0 with hf
  have hnn : ∀ y, 0 ≤ f y := fun y => by
    simp only [hf]
    split_ifs
    · exact Real.rpow_nonneg Metric.infDist_nonneg _
    · exact le_rfl
  have hint : Integrable f (volume.restrict G.cell) := by
    by_contra h
    rw [integral_undef h] at key
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn), key]

/-- The conjugate exponent of `256` is `256/255`. -/
theorem conj256 : Real.conjExponent 256 = 256 / 255 := by
  rw [Real.conjExponent]
  norm_num

/-- Weighted Hölder bound on the cell: a weight whose `256/255`-power integral is at most `M`
gives `∫ ‖f‖ₑ w ≤ ‖f‖_{L^256} M^{255/256}`. -/
theorem holder_weight (G : Geometry) {f : Pos → ℝ} (hf : Measurable f) (x : Pos) {w : Pos → ℝ}
    (hwm : Measurable w) {M : ℝ} (hM : 0 ≤ M)
    (hI : ∫⁻ y in G.cell, ENNReal.ofReal (w (x - y)) ^ (Real.conjExponent 256) ≤ ENNReal.ofReal M) :
    ∫⁻ y in G.cell, ‖f y‖ₑ * ENNReal.ofReal (w (x - y)) ≤
      eLpNorm f 256 (volume.restrict G.cell) *
        ENNReal.ofReal (M ^ (1 / Real.conjExponent 256)) := by
  have hgm : Measurable fun y : Pos => ENNReal.ofReal (w (x - y)) :=
    ENNReal.measurable_ofReal.comp (hwm.comp (measurable_const.sub measurable_id))
  have hfm : Measurable fun y : Pos => ‖f y‖ₑ := hf.enorm
  have H := holder_256 (volume.restrict G.cell) hfm hgm
  have hE : eLpNorm f 256 (volume.restrict G.cell) =
      (∫⁻ a, ‖f a‖ₑ ^ (256 : ℝ) ∂(volume.restrict G.cell)) ^ (1 / (256 : ℝ)) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
    norm_num
  have hq : (0 : ℝ) ≤ 1 / Real.conjExponent 256 := by
    rw [conj256]; norm_num
  calc ∫⁻ y in G.cell, ‖f y‖ₑ * ENNReal.ofReal (w (x - y))
      = ∫⁻ y in G.cell, (fun y => ‖f y‖ₑ) y * (fun y => ENNReal.ofReal (w (x - y))) y := rfl
    _ ≤ (∫⁻ a, ‖f a‖ₑ ^ (256 : ℝ) ∂(volume.restrict G.cell)) ^ (1 / (256 : ℝ)) *
          (∫⁻ a, ENNReal.ofReal (w (x - a)) ^ (Real.conjExponent 256) ∂(volume.restrict G.cell))
            ^ (1 / Real.conjExponent 256) := H
    _ ≤ (∫⁻ a, ‖f a‖ₑ ^ (256 : ℝ) ∂(volume.restrict G.cell)) ^ (1 / (256 : ℝ)) *
          (ENNReal.ofReal M) ^ (1 / Real.conjExponent 256) := by
          gcongr
    _ = eLpNorm f 256 (volume.restrict G.cell) *
          ENNReal.ofReal (M ^ (1 / Real.conjExponent 256)) := by
          rw [hE, ENNReal.ofReal_rpow_of_nonneg hM hq]


/-- Exponent bookkeeping: `(c r^(3-3q))^(1/q) = c^(1/q) r^(-3/256)` for `q = 256/255`. -/
theorem rpow_scale3 {c r : ℝ} (hc : 0 ≤ c) (hr : 0 < r) :
    (c * r ^ (3 - 3 * (256 / 255 : ℝ))) ^ (1 / (256 / 255 : ℝ)) =
      c ^ (1 / (256 / 255 : ℝ)) * r ^ (-(3 / 256 : ℝ)) := by
  rw [Real.mul_rpow hc (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le,
    show (3 - 3 * (256 / 255 : ℝ)) * (1 / (256 / 255 : ℝ)) = -(3 / 256 : ℝ) by norm_num]

/-- Real power of an indicator with a cut-off `a ≤ t`. -/
theorem pow_ite_le_real {t a p : ℝ} (ht : 0 ≤ t) :
    (if a ≤ t then t ^ (-p) else 0) ^ (256 / 255 : ℝ) =
      if a ≤ t then t ^ (-(p * (256 / 255 : ℝ))) else 0 := by
  split_ifs
  · rw [← Real.rpow_mul ht, neg_mul]
  · exact Real.zero_rpow (by norm_num)

/-- Real power of an indicator with a cut-off `t < R`. -/
theorem pow_ite_lt_real {t R p : ℝ} (ht : 0 ≤ t) :
    (if t < R then t ^ (-p) else 0) ^ (256 / 255 : ℝ) =
      if t < R then t ^ (-(p * (256 / 255 : ℝ))) else 0 := by
  split_ifs
  · rw [← Real.rpow_mul ht, neg_mul]
  · exact Real.zero_rpow (by norm_num)

/-- Far piece with the cut-off `r/2 ≤ d`: the `d^{-3}` tail. -/
theorem far_piece1 (G : Geometry) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → ∀ (x : Pos) (f : Pos → ℝ),
    Measurable f →
    ∫⁻ y in G.cell, ‖f y‖ₑ * ENNReal.ofReal (if r / 2 ≤ dper G (x - y) then dper G (x - y) ^ (-(3 : ℝ)) else 0)
      ≤ eLpNorm f 256 (volume.restrict G.cell) * ENNReal.ofReal (C * r ^ (-(3 / 256 : ℝ))) := by
  obtain ⟨Ct, hCt0, hT⟩ := tail_dyadic G (s := 3 * (256 / 255 : ℝ)) (by norm_num)
  have hc1 : 0 ≤ Ct * (1 / 2 : ℝ) ^ (3 - 3 * (256 / 255 : ℝ)) :=
    mul_nonneg hCt0 (Real.rpow_nonneg (by norm_num) _)
  refine ⟨(Ct * (1 / 2 : ℝ) ^ (3 - 3 * (256 / 255 : ℝ))) ^ (1 / (256 / 255 : ℝ)),
    Real.rpow_nonneg hc1 _, fun r hr x f hf => ?_⟩
  have hdm : Measurable fun z : Pos => dper G z :=
    (Metric.continuous_infDist_pt G.periods).measurable
  have hwm : Measurable fun z : Pos => if r / 2 ≤ dper G z then dper G z ^ (-(3 : ℝ)) else 0 :=
    Measurable.ite (measurableSet_le measurable_const hdm) (hdm.pow_const _) measurable_const
  have hI : ∫⁻ y in G.cell, ENNReal.ofReal (if r / 2 ≤ dper G (x - y) then dper G (x - y) ^ (-(3 : ℝ)) else 0)
        ^ (Real.conjExponent 256)
      ≤ ENNReal.ofReal (Ct * (1 / 2 : ℝ) ^ (3 - 3 * (256 / 255 : ℝ)) * r ^ (3 - 3 * (256 / 255 : ℝ))) := by
    rw [conj256]
    have heq : ∀ y : Pos, ENNReal.ofReal (if r / 2 ≤ dper G (x - y) then dper G (x - y) ^ (-(3 : ℝ)) else 0)
        ^ (256 / 255 : ℝ) = ENNReal.ofReal (if r / 2 ≤ dper G (x - y) then
          dper G (x - y) ^ (-(3 * (256 / 255 : ℝ))) else 0) := by
      intro y
      have hnn : 0 ≤ (if r / 2 ≤ dper G (x - y) then dper G (x - y) ^ (-(3 : ℝ)) else 0) := by
        split_ifs
        · exact Real.rpow_nonneg Metric.infDist_nonneg _
        · exact le_rfl
      rw [ENNReal.ofReal_rpow_of_nonneg hnn (by norm_num), pow_ite_le_real (dper_nonneg_lp G (x - y))]
    simp only [heq]
    have hsc : (r / 2) ^ (3 - 3 * (256 / 255 : ℝ)) =
        (1 / 2 : ℝ) ^ (3 - 3 * (256 / 255 : ℝ)) * r ^ (3 - 3 * (256 / 255 : ℝ)) := by
      rw [show r / 2 = (1 / 2 : ℝ) * r by ring, Real.mul_rpow (by norm_num) hr.le]
    have hT' := hT (r / 2) (by positivity) x
    rw [hsc, ← mul_assoc] at hT'
    exact hT'
  calc ∫⁻ y in G.cell, ‖f y‖ₑ * ENNReal.ofReal (if r / 2 ≤ dper G (x - y) then dper G (x - y) ^ (-(3 : ℝ)) else 0)
      ≤ eLpNorm f 256 (volume.restrict G.cell) * ENNReal.ofReal
          ((Ct * (1 / 2 : ℝ) ^ (3 - 3 * (256 / 255 : ℝ)) * r ^ (3 - 3 * (256 / 255 : ℝ))) ^
            (1 / Real.conjExponent 256)) :=
        holder_weight G hf x hwm (mul_nonneg hc1 (Real.rpow_nonneg hr.le _)) hI
    _ = _ := by rw [conj256, rpow_scale3 hc1 hr]

/-- Far piece with the cut-off `d < 9r/4`: the `(1/r) d^{-2}` shell. -/
theorem far_piece2 (G : Geometry) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 / 8 → ∀ (x : Pos)
    (f : Pos → ℝ), Measurable f →
    ∫⁻ y in G.cell, ‖f y‖ₑ * ENNReal.ofReal ((1 / r) *
        (if dper G (x - y) < 9 * r / 4 then dper G (x - y) ^ (-(2 : ℝ)) else 0))
      ≤ eLpNorm f 256 (volume.restrict G.cell) * ENNReal.ofReal (C * r ^ (-(3 / 256 : ℝ))) := by
  set c2 : ℝ := 4 * Real.pi / (3 - 2 * (256 / 255 : ℝ)) * (9 / 4 : ℝ) ^ (3 - 2 * (256 / 255 : ℝ))
    with hc2
  have hc2nn : 0 ≤ c2 := by
    have h3 : (0 : ℝ) < 3 - 2 * (256 / 255 : ℝ) := by norm_num
    rw [hc2]
    exact mul_nonneg (div_nonneg (by positivity) h3.le) (Real.rpow_nonneg (by norm_num) _)
  refine ⟨c2 ^ (1 / (256 / 255 : ℝ)), Real.rpow_nonneg hc2nn _, fun r hr hr8 x f hf => ?_⟩
  have hdm : Measurable fun z : Pos => dper G z :=
    (Metric.continuous_infDist_pt G.periods).measurable
  have hwm : Measurable fun z : Pos =>
      (1 / r) * (if dper G z < 9 * r / 4 then dper G z ^ (-(2 : ℝ)) else 0) :=
    measurable_const.mul
      (Measurable.ite (measurableSet_lt hdm measurable_const) (hdm.pow_const _) measurable_const)
  have hR2 : 9 * r / 4 ≤ 1 / 2 := by linarith
  have hR : 0 < 9 * r / 4 := by positivity
  have hid : (1 / r) ^ (256 / 255 : ℝ) * r ^ (3 - 2 * (256 / 255 : ℝ)) = r ^ (3 - 3 * (256 / 255 : ℝ)) := by
    rw [one_div, Real.inv_rpow hr.le, show (3 - 3 * (256 / 255 : ℝ)) = (3 - 2 * (256 / 255 : ℝ)) - 256 / 255 by ring,
      Real.rpow_sub hr (3 - 2 * (256 / 255 : ℝ)) (256 / 255)]
    ring
  have hI : ∫⁻ y in G.cell, ENNReal.ofReal ((1 / r) *
        (if dper G (x - y) < 9 * r / 4 then dper G (x - y) ^ (-(2 : ℝ)) else 0)) ^ (Real.conjExponent 256)
      ≤ ENNReal.ofReal (c2 * r ^ (3 - 3 * (256 / 255 : ℝ))) := by
    rw [conj256]
    have heq : ∀ y : Pos, ENNReal.ofReal ((1 / r) *
          (if dper G (x - y) < 9 * r / 4 then dper G (x - y) ^ (-(2 : ℝ)) else 0)) ^ (256 / 255 : ℝ)
        = ENNReal.ofReal ((1 / r) ^ (256 / 255 : ℝ)) *
          ENNReal.ofReal (if dper G (x - y) < 9 * r / 4 then dper G (x - y) ^ (-(2 * (256 / 255 : ℝ))) else 0) := by
      intro y
      have hnn : 0 ≤ (if dper G (x - y) < 9 * r / 4 then dper G (x - y) ^ (-(2 : ℝ)) else 0) := by
        split_ifs
        · exact Real.rpow_nonneg Metric.infDist_nonneg _
        · exact le_rfl
      have hinv : 0 ≤ (1 / r) := by positivity
      rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hinv hnn) (by norm_num),
        Real.mul_rpow (by positivity) hnn, ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
        pow_ite_lt_real (dper_nonneg_lp G (x - y))]
    simp only [heq]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      sing_lintegral G (s := 2 * (256 / 255 : ℝ)) (by norm_num) hR hR2 x,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
    apply ENNReal.ofReal_le_ofReal
    apply le_of_eq
    have hR' : (9 * r / 4 : ℝ) ^ (3 - 2 * (256 / 255 : ℝ)) =
        (9 / 4 : ℝ) ^ (3 - 2 * (256 / 255 : ℝ)) * r ^ (3 - 2 * (256 / 255 : ℝ)) := by
      rw [show 9 * r / 4 = (9 / 4 : ℝ) * r by ring, Real.mul_rpow (by norm_num) hr.le]
    rw [hR', ← hid, hc2]
    ring
  calc ∫⁻ y in G.cell, ‖f y‖ₑ * ENNReal.ofReal ((1 / r) *
        (if dper G (x - y) < 9 * r / 4 then dper G (x - y) ^ (-(2 : ℝ)) else 0))
      ≤ eLpNorm f 256 (volume.restrict G.cell) * ENNReal.ofReal
          ((c2 * r ^ (3 - 3 * (256 / 255 : ℝ))) ^ (1 / Real.conjExponent 256)) :=
        holder_weight G hf x hwm (mul_nonneg hc2nn (Real.rpow_nonneg hr.le _)) hI
    _ = _ := by rw [conj256, rpow_scale3 hc2nn hr]

/-- Measurability of the real indicator-power `t ↦ if a ≤ t then t^(-p) else 0`. -/
theorem measurable_ite_le (a p : ℝ) : Measurable fun t : ℝ => if a ≤ t then t ^ (-p) else 0 :=
  Measurable.ite (measurableSet_le measurable_const measurable_id) (measurable_id.pow_const _)
    measurable_const

/-- Measurability of the real indicator-power `t ↦ if t < R then t^(-p) else 0`. -/
theorem measurable_ite_lt (R p : ℝ) : Measurable fun t : ℝ => if t < R then t ^ (-p) else 0 :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const) (measurable_id.pow_const _)
    measurable_const

/-- Composition of a measurable real function with `y ↦ dper (x - y)`. -/
theorem measurable_dper_comp (G : Geometry) (x : Pos) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    Measurable fun y : Pos => φ (dper G (x - y)) := by
  have hd : Measurable fun z : Pos => dper G z :=
    (Metric.continuous_infDist_pt G.periods).measurable
  exact hφ.comp (hd.comp (measurable_const.sub measurable_id))

/-- Far-field Lipschitz bound on the cell: the translated far kernel difference, tested against
`f`, is controlled by `‖ξ‖ r^{-3/256} ‖f‖_{L^256}`. -/
theorem far_total (I : Interaction) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℝ), 0 < r → r ≤ 1 / 8 →
    ∀ (x ξ : Pos), 4 * ‖ξ‖ ≤ r → ∀ (f : Pos → ℝ), Measurable f →
    ∫⁻ y in I.geom.cell, ‖f y • (cutG I.geom r (x + ξ - y) • I.K (x + ξ - y) -
        cutG I.geom r (x - y) • I.K (x - y))‖ₑ
      ≤ ENNReal.ofReal (‖ξ‖ * C * r ^ (-(3 / 256 : ℝ))) * eLpNorm f 256 (volume.restrict I.geom.cell) := by
  obtain ⟨C0, hC0, hD⟩ := far_diff_bound I
  obtain ⟨C1, hC1, h1⟩ := far_piece1 I.geom
  obtain ⟨C2, hC2, h2⟩ := far_piece2 I.geom
  refine ⟨C0 * (C1 + C2), mul_nonneg hC0 (add_nonneg hC1 hC2), fun r hr hr8 x ξ hξ f hf => ?_⟩
  have ha0 : 0 ≤ ‖ξ‖ * C0 := mul_nonneg (norm_nonneg _) hC0
  have hinv : 0 ≤ 1 / r := le_of_lt (one_div_pos.mpr hr)
  have hconv : ∀ v : Pos, ‖v‖ₑ = ENNReal.ofReal ‖v‖ := fun v => (ofReal_norm v).symm
  have hfy : ∀ t : ℝ, ENNReal.ofReal ‖t‖ = ‖t‖ₑ := fun t => ofReal_norm t
  set φ1 : ℝ → ℝ := fun t => if r / 2 ≤ t then t ^ (-(3 : ℝ)) else 0 with hφ1
  set φ2 : ℝ → ℝ := fun t => (1 / r) * (if t < 9 * r / 4 then t ^ (-(2 : ℝ)) else 0) with hφ2
  have hφ1n : ∀ t : ℝ, 0 ≤ t → 0 ≤ φ1 t := fun t ht => by
    simp only [hφ1]
    split_ifs
    · exact Real.rpow_nonneg ht _
    · exact le_rfl
  have hφ2n : ∀ t : ℝ, 0 ≤ t → 0 ≤ φ2 t := fun t ht => by
    simp only [hφ2]
    split_ifs
    · exact mul_nonneg hinv (Real.rpow_nonneg ht _)
    · simp
  have hφ1m : Measurable φ1 := measurable_ite_le (r / 2) 3
  have hφ2m : Measurable φ2 := measurable_const.mul (measurable_ite_lt (9 * r / 4) 2)
  have hpt : ∀ y : Pos, ‖f y • (cutG I.geom r (x + ξ - y) • I.K (x + ξ - y) -
        cutG I.geom r (x - y) • I.K (x - y))‖ₑ ≤
      ‖f y‖ₑ * (ENNReal.ofReal (‖ξ‖ * C0) * ENNReal.ofReal (φ1 (dper I.geom (x - y))) +
        ENNReal.ofReal (‖ξ‖ * C0) * ENNReal.ofReal (φ2 (dper I.geom (x - y)))) := by
    intro y
    have e : x + ξ - y = (x - y) + ξ := by abel
    rw [e]
    have hD' := hD r hr (x - y) ξ hξ
    have key : ‖f y • (cutG I.geom r (x - y + ξ) • I.K (x - y + ξ) -
        cutG I.geom r (x - y) • I.K (x - y))‖ ≤
        ‖f y‖ * (‖ξ‖ * C0 * φ1 (dper I.geom (x - y)) + ‖ξ‖ * C0 * φ2 (dper I.geom (x - y))) := by
      rw [norm_smul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      refine hD'.trans (le_of_eq ?_)
      simp only [hφ1, hφ2]
      ring
    have h1n : 0 ≤ ‖ξ‖ * C0 * φ1 (dper I.geom (x - y)) :=
      mul_nonneg ha0 (hφ1n _ (dper_nonneg_lp I.geom _))
    have h2n : 0 ≤ ‖ξ‖ * C0 * φ2 (dper I.geom (x - y)) :=
      mul_nonneg ha0 (hφ2n _ (dper_nonneg_lp I.geom _))
    calc ‖f y • (cutG I.geom r (x - y + ξ) • I.K (x - y + ξ) -
          cutG I.geom r (x - y) • I.K (x - y))‖ₑ
        = ENNReal.ofReal ‖f y • (cutG I.geom r (x - y + ξ) • I.K (x - y + ξ) -
          cutG I.geom r (x - y) • I.K (x - y))‖ := hconv _
      _ ≤ ENNReal.ofReal (‖f y‖ * (‖ξ‖ * C0 * φ1 (dper I.geom (x - y)) +
          ‖ξ‖ * C0 * φ2 (dper I.geom (x - y)))) := ENNReal.ofReal_le_ofReal key
      _ = ENNReal.ofReal ‖f y‖ * (ENNReal.ofReal (‖ξ‖ * C0 * φ1 (dper I.geom (x - y))) +
          ENNReal.ofReal (‖ξ‖ * C0 * φ2 (dper I.geom (x - y)))) := by
        rw [ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_add h1n h2n]
      _ = ‖f y‖ₑ * (ENNReal.ofReal (‖ξ‖ * C0) * ENNReal.ofReal (φ1 (dper I.geom (x - y))) +
          ENNReal.ofReal (‖ξ‖ * C0) * ENNReal.ofReal (φ2 (dper I.geom (x - y)))) := by
        rw [hfy, ENNReal.ofReal_mul ha0, ENNReal.ofReal_mul ha0]
  have hdn : Measurable fun y : Pos => dper I.geom (x - y) := by
    have hd : Measurable fun z : Pos => dper I.geom z :=
      (Metric.continuous_infDist_pt I.geom.periods).measurable
    exact hd.comp (measurable_const.sub measurable_id)
  have hm1 : Measurable fun y : Pos => ‖f y‖ₑ * (ENNReal.ofReal (‖ξ‖ * C0) *
      ENNReal.ofReal (φ1 (dper I.geom (x - y)))) :=
    hf.enorm.mul (measurable_const.mul (ENNReal.measurable_ofReal.comp (measurable_dper_comp I.geom x hφ1m)))
  have hsplit : ENNReal.ofReal (‖ξ‖ * (C0 * (C1 + C2)) * r ^ (-(3 / 256 : ℝ))) =
      ENNReal.ofReal (‖ξ‖ * C0) * ENNReal.ofReal (C1 * r ^ (-(3 / 256 : ℝ))) +
        ENNReal.ofReal (‖ξ‖ * C0) * ENNReal.ofReal (C2 * r ^ (-(3 / 256 : ℝ))) := by
    rw [← ENNReal.ofReal_mul ha0, ← ENNReal.ofReal_mul ha0, ← ENNReal.ofReal_add
      (mul_nonneg ha0 (mul_nonneg hC1 (Real.rpow_nonneg hr.le _)))
      (mul_nonneg ha0 (mul_nonneg hC2 (Real.rpow_nonneg hr.le _)))]
    congr 1
    ring
  calc ∫⁻ y in I.geom.cell, ‖f y • (cutG I.geom r (x + ξ - y) • I.K (x + ξ - y) -
          cutG I.geom r (x - y) • I.K (x - y))‖ₑ
      ≤ ∫⁻ y in I.geom.cell, (‖f y‖ₑ * (ENNReal.ofReal (‖ξ‖ * C0) *
          ENNReal.ofReal (φ1 (dper I.geom (x - y)))) +
          ‖f y‖ₑ * (ENNReal.ofReal (‖ξ‖ * C0) * ENNReal.ofReal (φ2 (dper I.geom (x - y))))) :=
        lintegral_mono (fun y => (hpt y).trans (le_of_eq (mul_add _ _ _)))
    _ = (∫⁻ y in I.geom.cell, ‖f y‖ₑ * (ENNReal.ofReal (‖ξ‖ * C0) *
          ENNReal.ofReal (φ1 (dper I.geom (x - y))))) +
        ∫⁻ y in I.geom.cell, ‖f y‖ₑ * (ENNReal.ofReal (‖ξ‖ * C0) *
          ENNReal.ofReal (φ2 (dper I.geom (x - y)))) :=
        lintegral_add_left hm1 _
    _ = ENNReal.ofReal (‖ξ‖ * C0) * (∫⁻ y in I.geom.cell, ‖f y‖ₑ *
          ENNReal.ofReal (φ1 (dper I.geom (x - y)))) +
        ENNReal.ofReal (‖ξ‖ * C0) * (∫⁻ y in I.geom.cell, ‖f y‖ₑ *
          ENNReal.ofReal (φ2 (dper I.geom (x - y)))) := by
        have eA : ∫⁻ y in I.geom.cell, ‖f y‖ₑ * (ENNReal.ofReal (‖ξ‖ * C0) *
              ENNReal.ofReal (φ1 (dper I.geom (x - y)))) =
            ENNReal.ofReal (‖ξ‖ * C0) * (∫⁻ y in I.geom.cell, ‖f y‖ₑ *
              ENNReal.ofReal (φ1 (dper I.geom (x - y)))) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact lintegral_congr (fun y => by ring)
        have eB : ∫⁻ y in I.geom.cell, ‖f y‖ₑ * (ENNReal.ofReal (‖ξ‖ * C0) *
              ENNReal.ofReal (φ2 (dper I.geom (x - y)))) =
            ENNReal.ofReal (‖ξ‖ * C0) * (∫⁻ y in I.geom.cell, ‖f y‖ₑ *
              ENNReal.ofReal (φ2 (dper I.geom (x - y)))) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact lintegral_congr (fun y => by ring)
        rw [eA, eB]
    _ ≤ ENNReal.ofReal (‖ξ‖ * C0) * (eLpNorm f 256 (volume.restrict I.geom.cell) *
          ENNReal.ofReal (C1 * r ^ (-(3 / 256 : ℝ)))) +
        ENNReal.ofReal (‖ξ‖ * C0) * (eLpNorm f 256 (volume.restrict I.geom.cell) *
          ENNReal.ofReal (C2 * r ^ (-(3 / 256 : ℝ)))) :=
        add_le_add (mul_le_mul_of_nonneg_left (h1 r hr x f hf) (zero_le))
          (mul_le_mul_of_nonneg_left (h2 r hr hr8 x f hf) zero_le)
    _ = ENNReal.ofReal (‖ξ‖ * (C0 * (C1 + C2)) * r ^ (-(3 / 256 : ℝ))) *
          eLpNorm f 256 (volume.restrict I.geom.cell) := by
        rw [hsplit]
        ring

/-- The distance to the periods is invariant under adding a period. -/
theorem dper_add_period (G : Geometry) {p : Pos} (hp : p ∈ G.periods) (z : Pos) :
    dper G (z + p) = dper G z := by
  cases G with
  | whole =>
    have hp0 : p = 0 := Set.mem_singleton_iff.1 hp
    subst hp0
    simp
  | torus => exact dper_torus_add_lattice hp z

/-- The norm of a `Pos`-vector as an extended nonnegative real. -/
theorem enorm_eq_ofReal_norm_pos (v : Pos) : ‖v‖ₑ = ENNReal.ofReal ‖v‖ := (ofReal_norm v).symm

open Classical in
/-- The near part of the kernel: `K` times `1 - cutG` off the periods, zero on the periods.
It is periodic on all of `Pos` and vanishes where `2 r ≤ dper`. -/
noncomputable def limNearK (I : Interaction) (r : ℝ) (z : Pos) : Pos :=
  if z ∈ I.geom.periods then 0 else (1 - cutG I.geom r z) • I.K z

/-- The near kernel is periodic. -/
theorem limNearK_periodic (I : Interaction) (r : ℝ) {p : Pos} (hp : p ∈ I.geom.periods) (z : Pos) :
    limNearK I r (z + p) = limNearK I r z := by
  have hmem : z + p ∈ I.geom.periods ↔ z ∈ I.geom.periods := by
    constructor
    · intro h
      have := (periods_add_sub_mem I.geom h hp).2
      simpa using this
    · intro h
      exact (periods_add_sub_mem I.geom h hp).1
  unfold limNearK
  by_cases hz : z ∈ I.geom.periods
  · rw [if_pos hz, if_pos (hmem.2 hz)]
  · have hz' : z + p ∉ I.geom.periods := fun h => hz (hmem.1 h)
    rw [if_neg hz, if_neg hz', K_add_period I hp hz]
    have hc : cutG I.geom r (z + p) = cutG I.geom r z := by
      unfold cutG
      rw [dper_add_period I.geom hp z]
    rw [hc]

/-- The near kernel vanishes where `2 r ≤ dper`. -/
theorem limNearK_zero_of (I : Interaction) {r : ℝ} (hr : 0 < r) {z : Pos} (hd : 2 * r ≤ dper I.geom z) :
    limNearK I r z = 0 := by
  unfold limNearK
  split_ifs with hz
  · rfl
  · rw [cutG_eq_one I.geom hr hd]
    simp

/-- The near kernel is dominated by the kernel. -/
theorem limNearK_norm_le (I : Interaction) (r : ℝ) (z : Pos) : ‖limNearK I r z‖ ≤ ‖I.K z‖ := by
  unfold limNearK
  split_ifs with hz
  · simp
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [cutG_le_one I.geom (r := r) (z := z)])]
    apply mul_le_of_le_one_left (norm_nonneg _)
    linarith [cutG_nonneg I.geom (r := r) (z := z)]

/-- Off the periods the kernel splits as near part plus far part. -/
theorem K_decomp (I : Interaction) (r : ℝ) {z : Pos} (hz : z ∉ I.geom.periods) :
    I.K z = limNearK I r z + cutG I.geom r z • I.K z := by
  unfold limNearK
  rw [if_neg hz, ← add_smul, sub_add_cancel, one_smul]

/-- Near-part estimate: the near kernel integral against `Δ` is bounded by its `L^256` norm
times `r^{1-3/256}`, uniformly in `x`. -/
theorem near_diff_bound (I : Interaction) : ∃ Cn : ℝ, 0 ≤ Cn ∧ ∀ (r : ℝ), 0 < r → r ≤ 1 / 4 →
    ∀ (x : Pos) (Δ : Pos → ℝ), Measurable Δ → eLpNorm Δ 256 (volume.restrict I.geom.cell) < ⊤ →
    ‖∫ y in I.geom.cell, Δ y • limNearK I r (x - y)‖
      ≤ Cn * (2 * r) ^ (1 - 3 / (256 : ℝ)) * (eLpNorm Δ 256 (volume.restrict I.geom.cell)).toReal := by
  obtain ⟨Cc, hCc, hnl⟩ := near_lintegral_norm_le I
  refine ⟨Cc, hCc, fun r hr hr4 x Δ hΔ hfin => ?_⟩
  have hR : (0 : ℝ) < 2 * r := by linarith
  have hR2 : 2 * r ≤ 1 / 2 := by linarith
  have h1 := norm_integral_le_lintegral_norm (μ := volume.restrict I.geom.cell)
    (fun y : Pos => Δ y • limNearK I r (x - y))
  have h2 : ∫⁻ y in I.geom.cell, ENNReal.ofReal ‖Δ y • limNearK I r (x - y)‖ ≤
      ∫⁻ y in I.geom.cell, ENNReal.ofReal
        ‖(if dper I.geom (x - y) < 2 * r then Δ y • I.K (x - y) else 0)‖ := by
    apply lintegral_mono
    intro y
    apply ENNReal.ofReal_le_ofReal
    by_cases hd : dper I.geom (x - y) < 2 * r
    · rw [if_pos hd, norm_smul, norm_smul]
      exact mul_le_mul_of_nonneg_left (limNearK_norm_le I r _) (norm_nonneg _)
    · rw [if_neg hd, limNearK_zero_of I hr (not_lt.1 hd)]
      simp
  have h3 := hnl Δ hΔ x (2 * r) hR hR2 hfin
  have hmain : ∫⁻ y in I.geom.cell, ENNReal.ofReal ‖Δ y • limNearK I r (x - y)‖ ≤
      ENNReal.ofReal ((eLpNorm Δ 256 (volume.restrict I.geom.cell)).toReal *
        (Cc * (2 * r) ^ (1 - 3 / (256 : ℝ)))) := by
    refine h2.trans (h3.trans (le_of_eq ?_))
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin.ne]
  calc ‖∫ y in I.geom.cell, Δ y • limNearK I r (x - y)‖
      ≤ (∫⁻ y in I.geom.cell, ENNReal.ofReal ‖Δ y • limNearK I r (x - y)‖).toReal := h1
    _ ≤ (eLpNorm Δ 256 (volume.restrict I.geom.cell)).toReal *
          (Cc * (2 * r) ^ (1 - 3 / (256 : ℝ))) :=
        ENNReal.toReal_le_of_le_ofReal
          (mul_nonneg ENNReal.toReal_nonneg (mul_nonneg hCc (Real.rpow_nonneg (by linarith) _))) hmain
    _ = Cc * (2 * r) ^ (1 - 3 / (256 : ℝ)) * (eLpNorm Δ 256 (volume.restrict I.geom.cell)).toReal := by
        ring

/-- The cut-off function is measurable. -/
theorem measurable_cutG (G : Geometry) (r : ℝ) : Measurable fun z : Pos => cutG G r z := by
  have hd : Measurable fun z : Pos => dper G z :=
    (Metric.continuous_infDist_pt G.periods).measurable
  unfold cutG
  exact measurable_const.min (measurable_const.max ((hd.div_const r).sub_const 1))

/-- The near kernel is measurable. -/
theorem measurable_limNearK (I : Interaction) (r : ℝ) : Measurable (limNearK I r) := by
  unfold limNearK
  refine Measurable.ite (periods_countable I.geom).measurableSet measurable_const ?_
  exact (measurable_const.sub (measurable_cutG I.geom r)).smul (kernel_measurable I)

/-- Integrability of the near piece, dominated by the full kernel piece. -/
theorem integrable_near_piece (I : Interaction) (r : ℝ) {a : Pos → ℝ} (ha : Measurable a) {x' : Pos}
    (hint : Integrable (fun y => a y • I.K (x' - y)) (volume.restrict I.geom.cell)) :
    Integrable (fun y => a y • limNearK I r (x' - y)) (volume.restrict I.geom.cell) := by
  refine Integrable.mono hint.norm ?_ (ae_of_all _ fun y => ?_)
  · exact (ha.smul ((measurable_limNearK I r).comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (norm_nonneg _), norm_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (limNearK_norm_le I r _) (norm_nonneg _)

/-- Integrability of the far piece, dominated by the full kernel piece. -/
theorem integrable_far_piece (I : Interaction) (r : ℝ) {a : Pos → ℝ} (ha : Measurable a) {x' : Pos}
    (hint : Integrable (fun y => a y • I.K (x' - y)) (volume.restrict I.geom.cell)) :
    Integrable (fun y => a y • (cutG I.geom r (x' - y) • I.K (x' - y)))
      (volume.restrict I.geom.cell) := by
  refine Integrable.mono hint.norm ?_ (ae_of_all _ fun y => ?_)
  · have hm : Measurable fun y : Pos => cutG I.geom r (x' - y) • I.K (x' - y) :=
      ((measurable_cutG I.geom r).comp (measurable_const.sub measurable_id)).smul
        ((kernel_measurable I).comp (measurable_const.sub measurable_id))
    exact (ha.smul hm).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (norm_nonneg _), norm_smul, norm_smul, norm_smul]
    have hc : ‖cutG I.geom r (x' - y)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (cutG_nonneg I.geom r (x' - y))]
      exact cutG_le_one I.geom r (x' - y)
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hc) (norm_nonneg _)

/-- Abstract one-step bound for the field: the translated-density difference controls the near
part and the full density controls the far part. -/
theorem step_abstract (I : Interaction) : ∃ Cn Cf : ℝ, 0 ≤ Cn ∧ 0 ≤ Cf ∧
    ∀ (r : ℝ), 0 < r → r ≤ 1 / 8 → ∀ (ρ Δ : Pos → ℝ) (ξ x : Pos), 4 * ‖ξ‖ ≤ r →
      Measurable ρ → (∀ p ∈ I.geom.periods, ∀ w : Pos, ρ (w + p) = ρ w) →
      eLpNorm ρ 1 (volume.restrict I.geom.cell) < ⊤ →
      eLpNorm ρ 256 (volume.restrict I.geom.cell) < ⊤ →
      Measurable Δ → eLpNorm Δ 1 (volume.restrict I.geom.cell) < ⊤ →
      eLpNorm Δ 256 (volume.restrict I.geom.cell) < ⊤ →
      (∀ᵐ y ∂(volume.restrict I.geom.cell), Δ y = ρ (y + ξ) - ρ y) →
      ‖kconv I ρ (x + ξ) - kconv I ρ x‖ ≤
        Cn * (2 * r) ^ (1 - 3 / (256 : ℝ)) * (eLpNorm Δ 256 (volume.restrict I.geom.cell)).toReal +
        ‖ξ‖ * Cf * r ^ (-(3 / 256 : ℝ)) * (eLpNorm ρ 256 (volume.restrict I.geom.cell)).toReal := by
  obtain ⟨Cn, hCn, hN⟩ := near_diff_bound I
  obtain ⟨Cf, hCf, hF⟩ := far_total I
  obtain ⟨CK, hCK, hKI⟩ := kconv_bound I
  refine ⟨Cn, Cf, hCn, hCf, fun r hr hr8 ρ Δ ξ x hξ hρm hρper hρ1 hρ256 hΔm hΔ1 hΔ256 hΔae => ?_⟩
  have hIρ : ∀ x' : Pos, Integrable (fun y => ρ y • I.K (x' - y)) (volume.restrict I.geom.cell) :=
    fun x' => (hKI ρ hρm hρ1 hρ256 x').1
  have hIΔ : ∀ x' : Pos, Integrable (fun y => Δ y • I.K (x' - y)) (volume.restrict I.geom.cell) :=
    fun x' => (hKI Δ hΔm hΔ1 hΔ256 x').1
  -- the decomposition of the field into near and far parts
  have hsplit : ∀ x' : Pos, kconv I ρ x' =
      (∫ y in I.geom.cell, ρ y • limNearK I r (x' - y)) +
        ∫ y in I.geom.cell, ρ y • (cutG I.geom r (x' - y) • I.K (x' - y)) := by
    intro x'
    unfold kconv
    rw [← integral_add (integrable_near_piece I r hρm (hIρ x'))
      (integrable_far_piece I r hρm (hIρ x'))]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (ae_notMem_periods I.geom x')] with y hy
    conv_lhs => rw [K_decomp I r hy]
    rw [smul_add]
  -- shift of the near part by the period-invariant cell
  have hshift : ∫ y in I.geom.cell, ρ (y + ξ) • limNearK I r (x - y) =
      ∫ y in I.geom.cell, ρ y • limNearK I r (x + ξ - y) := by
    have hper : ∀ p ∈ I.geom.periods, ∀ w : Pos,
        (fun w : Pos => ρ w • limNearK I r (x + ξ - w)) (w + p) =
          (fun w : Pos => ρ w • limNearK I r (x + ξ - w)) w := by
      intro p hp w
      simp only
      rw [hρper p hp w]
      congr 1
      have e : x + ξ - (w + p) = (x + ξ - w) - p := by abel
      rw [e]
      have := limNearK_periodic I r (p := p) hp ((x + ξ - w) - p)
      rw [sub_add_cancel] at this
      exact this.symm
    have hs := cell_shift_integral I.geom (fun w : Pos => ρ w • limNearK I r (x + ξ - w)) hper (-ξ)
    have e2 : ∀ y : Pos, x + ξ - (y + ξ) = x - y := fun y => by abel
    simp only [sub_neg_eq_add, e2] at hs
    exact hs
  -- near difference equals the integral of Δ against the near kernel
  have hf0 : Integrable (fun y => ρ y • limNearK I r (x - y)) (volume.restrict I.geom.cell) :=
    integrable_near_piece I r hρm (hIρ x)
  have hf1 : Integrable (fun y => ρ (y + ξ) • limNearK I r (x - y)) (volume.restrict I.geom.cell) := by
    have hadd := (integrable_near_piece I r hρm (hIρ x)).add
      (integrable_near_piece I r hΔm (hIΔ x))
    refine hadd.congr ?_
    filter_upwards [hΔae] with y hy
    simp only [Pi.add_apply]
    rw [hy, ← add_smul, add_sub_cancel]
  have hNd : (∫ y in I.geom.cell, ρ y • limNearK I r (x + ξ - y)) -
      (∫ y in I.geom.cell, ρ y • limNearK I r (x - y)) =
      ∫ y in I.geom.cell, Δ y • limNearK I r (x - y) := by
    rw [← hshift, ← integral_sub hf1 hf0]
    apply integral_congr_ae
    filter_upwards [hΔae] with y hy
    rw [hy, sub_smul]
  -- far difference
  have hP : (∫ y in I.geom.cell, ρ y • (cutG I.geom r (x + ξ - y) • I.K (x + ξ - y))) -
      (∫ y in I.geom.cell, ρ y • (cutG I.geom r (x - y) • I.K (x - y))) =
      ∫ y in I.geom.cell, ρ y • (cutG I.geom r (x + ξ - y) • I.K (x + ξ - y) -
        cutG I.geom r (x - y) • I.K (x - y)) := by
    rw [← integral_sub (integrable_far_piece I r hρm (hIρ (x + ξ)))
      (integrable_far_piece I r hρm (hIρ x))]
    apply integral_congr_ae
    filter_upwards with y
    rw [smul_sub]
  have hsum : kconv I ρ (x + ξ) - kconv I ρ x =
      (∫ y in I.geom.cell, ρ y • limNearK I r (x + ξ - y)) -
        (∫ y in I.geom.cell, ρ y • limNearK I r (x - y)) +
      ((∫ y in I.geom.cell, ρ y • (cutG I.geom r (x + ξ - y) • I.K (x + ξ - y))) -
        (∫ y in I.geom.cell, ρ y • (cutG I.geom r (x - y) • I.K (x - y)))) := by
    rw [hsplit (x + ξ), hsplit x]
    abel
  rw [hsum, hNd, hP]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact hN r hr (by linarith) x Δ hΔm hΔ256
  · -- the far part via the Hölder estimate
    have hbd := norm_integral_le_lintegral_norm (μ := volume.restrict I.geom.cell)
      (fun y : Pos => ρ y • (cutG I.geom r (x + ξ - y) • I.K (x + ξ - y) -
        cutG I.geom r (x - y) • I.K (x - y)))
    have hlint : ∫⁻ y in I.geom.cell, ENNReal.ofReal
        ‖ρ y • (cutG I.geom r (x + ξ - y) • I.K (x + ξ - y) -
          cutG I.geom r (x - y) • I.K (x - y))‖ ≤
        ENNReal.ofReal (‖ξ‖ * Cf * r ^ (-(3 / 256 : ℝ))) *
          eLpNorm ρ 256 (volume.restrict I.geom.cell) := by
      have := hF r hr hr8 x ξ hξ ρ hρm
      calc ∫⁻ y in I.geom.cell, ENNReal.ofReal
            ‖ρ y • (cutG I.geom r (x + ξ - y) • I.K (x + ξ - y) -
              cutG I.geom r (x - y) • I.K (x - y))‖
          = ∫⁻ y in I.geom.cell, ‖ρ y • (cutG I.geom r (x + ξ - y) • I.K (x + ξ - y) -
              cutG I.geom r (x - y) • I.K (x - y))‖ₑ :=
            lintegral_congr (fun y => (enorm_eq_ofReal_norm_pos _).symm)
        _ ≤ _ := this
    have hfin := hlint
    have hc0 : 0 ≤ ‖ξ‖ * Cf * r ^ (-(3 / 256 : ℝ)) :=
      mul_nonneg (mul_nonneg (norm_nonneg _) hCf) (Real.rpow_nonneg hr.le _)
    have hmain : ∫⁻ y in I.geom.cell, ENNReal.ofReal
        ‖ρ y • (cutG I.geom r (x + ξ - y) • I.K (x + ξ - y) -
          cutG I.geom r (x - y) • I.K (x - y))‖ ≤
        ENNReal.ofReal ((‖ξ‖ * Cf * r ^ (-(3 / 256 : ℝ))) *
          (eLpNorm ρ 256 (volume.restrict I.geom.cell)).toReal) := by
      refine hfin.trans (le_of_eq ?_)
      rw [ENNReal.ofReal_mul hc0, ENNReal.ofReal_toReal hρ256.ne]
    have hfinal := ENNReal.toReal_le_of_le_ofReal (mul_nonneg hc0 ENNReal.toReal_nonneg) hmain
    exact hbd.trans hfinal

/-- Power identity for the near scale: `(2r)^{253/256} t^{-3/2} = 4^{-253/256} t^{-9/512}`
at `r = t^{3/2}/8`. -/
theorem rpow_near_id {t : ℝ} (ht : 0 < t) :
    (2 * (t ^ (3 / 2 : ℝ) / 8)) ^ (1 - 3 / (256 : ℝ)) * t ^ (-(3 / 2 : ℝ)) =
      (1 / 4 : ℝ) ^ (1 - 3 / (256 : ℝ)) * t ^ (-(9 / (2 * 256) : ℝ)) := by
  have h2 : 2 * (t ^ (3 / 2 : ℝ) / 8) = t ^ (3 / 2 : ℝ) * (1 / 4) := by ring
  rw [h2, Real.mul_rpow (Real.rpow_nonneg ht.le _) (by norm_num), ← Real.rpow_mul ht.le]
  have hexp : t ^ ((3 / 2 : ℝ) * (1 - 3 / (256 : ℝ))) * t ^ (-(3 / 2 : ℝ)) =
      t ^ (-(9 / (2 * 256) : ℝ)) := by
    rw [← Real.rpow_add ht]
    congr 1
    norm_num
  rw [mul_right_comm, hexp, mul_comm]

/-- Power identity for the far scale: `r^{-3/256} = 8^{3/256}-type constant · t^{-9/512}`
at `r = t^{3/2}/8`. -/
theorem rpow_far_id {t : ℝ} (ht : 0 < t) :
    (t ^ (3 / 2 : ℝ) / 8) ^ (-(3 / 256 : ℝ)) =
      (1 / 8 : ℝ) ^ (-(3 / 256 : ℝ)) * t ^ (-(9 / (2 * 256) : ℝ)) := by
  have h8 : t ^ (3 / 2 : ℝ) / 8 = t ^ (3 / 2 : ℝ) * (1 / 8) := by ring
  rw [h8, Real.mul_rpow (Real.rpow_nonneg ht.le _) (by norm_num), ← Real.rpow_mul ht.le, mul_comm]
  congr 1
  congr 1
  norm_num

/-- A pointwise step bound with a uniform constant telescopes to a Lipschitz bound. -/
theorem lipschitz_of_steps {E : Pos → Pos} {r K : ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    (hstep : ∀ x ξ : Pos, 4 * ‖ξ‖ ≤ r → ‖E (x + ξ) - E x‖ ≤ K * ‖ξ‖) (x y : Pos) :
    ‖E y - E x‖ ≤ K * ‖y - x‖ := by
  set v : Pos := y - x with hv
  set n : ℕ := ⌈4 * ‖v‖ / r⌉₊ + 1 with hn
  have hnpos : (0 : ℝ) < n := by
    rw [hn]
    push_cast
    positivity
  have hnr : 4 * ‖v‖ / r ≤ (n : ℝ) := by
    have h1 := Nat.le_ceil (4 * ‖v‖ / r)
    rw [hn]
    push_cast
    linarith
  have h3 : 4 * ‖v‖ ≤ (n : ℝ) * r := by
    rwa [div_le_iff₀ hr] at hnr
  set ξ : Pos := (1 / (n : ℝ)) • v with hξdef
  have hξn : ‖ξ‖ = ‖v‖ / n := by
    rw [hξdef, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    ring
  have hξr : 4 * ‖ξ‖ ≤ r := by
    rw [hξn]
    have e : 4 * (‖v‖ / n) = 4 * ‖v‖ / n := by ring
    rw [e, div_le_iff₀ hnpos]
    linarith
  set f : ℕ → Pos := fun k => E (x + ((k : ℝ) / n) • v) with hf
  have hstepk : ∀ k : ℕ, ‖f (k + 1) - f k‖ ≤ K * ‖ξ‖ := by
    intro k
    have e : x + (((k + 1 : ℕ) : ℝ) / n) • v = (x + ((k : ℝ) / n) • v) + ξ := by
      rw [hξdef]
      push_cast
      module
    simp only [hf]
    rw [e]
    exact hstep _ ξ hξr
  have htele : E y - E x = ∑ k ∈ Finset.range n, (f (k + 1) - f k) := by
    rw [Finset.sum_range_sub f n]
    have e1 : x + ((n : ℝ) / n) • v = y := by
      rw [div_self hnpos.ne', one_smul, hv]
      abel
    have e0 : x + (((0 : ℕ) : ℝ) / n) • v = x := by simp
    simp only [hf]
    rw [e1, e0]
  have hsum : ‖E y - E x‖ ≤ ∑ _k ∈ Finset.range n, K * ‖ξ‖ := by
    rw [htele]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hstepk k)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hfin : (n : ℝ) * (K * ‖ξ‖) = K * ‖v‖ := by
    rw [hξn]
    field_simp
  rw [hfin] at hsum
  exact hsum

/-- One-step Lipschitz bound for the field at a fixed time, with a constant independent of `t`
(up to the explicit power `t^{-9/512}`) and of the step. -/
theorem step_time (I : Interaction) {T : ℝ} (hT : T ∈ Ioc (0 : ℝ) 1) {Bd : ℝ} {h : ℝ → Phase → ℝ}
    (hh : BSolution I.geom T h Bd) (C1 : ℝ)
    (htr : ∀ t ∈ Ioc (0 : ℝ) T, ∀ ξ : Pos,
      normB I.geom (fun z => h t (z.1 + ξ, z.2) - h t z) ≤
        ENNReal.ofReal (C1 * ‖ξ‖ * t ^ (-(3 / 2 : ℝ)))) :
    ∃ K0 : ℝ, 0 ≤ K0 ∧ ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ξ : Pos, 4 * ‖ξ‖ ≤ t ^ (3 / 2 : ℝ) / 8 →
      ‖fieldOf I h t (x + ξ) - fieldOf I h t x‖ ≤ K0 * t ^ (-(9 / (2 * 256) : ℝ)) * ‖ξ‖ := by
  obtain ⟨Cn, Cf, hCn, hCf, hS⟩ := step_abstract I
  obtain ⟨Cρ, hCρ, hρb⟩ := rho_bounds I.geom
  have hT1 : T ≤ 1 := hT.2
  have hC1'0 : 0 ≤ max C1 0 := le_max_right _ _
  have hBp0 : 0 ≤ max Bd 0 := le_max_right _ _
  have hc1n : 0 ≤ (1 / 4 : ℝ) ^ (1 - 3 / (256 : ℝ)) := Real.rpow_nonneg (by norm_num) _
  have hc2n : 0 ≤ (1 / 8 : ℝ) ^ (-(3 / 256 : ℝ)) := Real.rpow_nonneg (by norm_num) _
  refine ⟨Cn * (1 / 4 : ℝ) ^ (1 - 3 / (256 : ℝ)) * Cρ * max C1 0 +
      Cf * (1 / 8 : ℝ) ^ (-(3 / 256 : ℝ)) * Cρ * max Bd 0,
    add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCn hc1n) hCρ) hC1'0)
      (mul_nonneg (mul_nonneg (mul_nonneg hCf hc2n) hCρ) hBp0), fun t ht x ξ hξ => ?_⟩
  have ht0 : 0 < t := ht.1
  have htT : t ≤ 1 := le_trans ht.2 hT1
  have hm : ∀ s : ℝ, Measurable (h s) := fun s =>
    hh.meas.comp (measurable_const.prodMk measurable_id)
  have hper : ∀ s : ℝ, ∀ y ∈ I.geom.periods, ∀ z : Phase, h s (z.1 + y, z.2) = h s z := hh.periodic
  have hmt : Measurable (fun z : Phase => h t (z.1 + ξ, z.2)) :=
    (hm t).comp ((measurable_fst.add_const ξ).prodMk measurable_snd)
  have hgper : ∀ y ∈ I.geom.periods, ∀ z : Phase, h t (z.1 + y + ξ, z.2) = h t (z.1 + ξ, z.2) := by
    intro y hy z
    rw [show z.1 + y + ξ = (z.1 + ξ) + y by abel]
    exact hper t y hy (z.1 + ξ, z.2)
  have hDper : ∀ y ∈ I.geom.periods, ∀ z : Phase,
      h t ((z.1 + y) + ξ, z.2) - h t (z.1 + y, z.2) = h t (z.1 + ξ, z.2) - h t z := by
    intro y hy z
    rw [hgper y hy z, hper t y hy z]
  have hDm : Measurable (fun z : Phase => h t (z.1 + ξ, z.2) - h t z) := hmt.sub (hm t)
  have hnB : normB I.geom (h t) ≤ ENNReal.ofReal Bd := hh.bound t ⟨ht.1.le, ht.2⟩
  have hnB' : normB I.geom (h t) ≤ ENNReal.ofReal (max Bd 0) :=
    hnB.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hnBfin : normB I.geom (h t) < ⊤ := lt_of_le_of_lt hnB' ENNReal.ofReal_lt_top
  have hnBtr : normB I.geom (fun z => h t (z.1 + ξ, z.2)) < ⊤ := by
    rw [normB_shift I.geom (hm t) (hper t) ξ]
    exact hnBfin
  have hDB : normB I.geom (fun z => h t (z.1 + ξ, z.2) - h t z) ≤
      ENNReal.ofReal (max C1 0 * ‖ξ‖ * t ^ (-(3 / 2 : ℝ))) := by
    refine (htr t ht ξ).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      (Real.rpow_nonneg ht0.le _)
  -- density bounds for the translated difference and for the density itself
  have hρ := hρb (hm t) (hper t)
  have hρfin : eLpNorm (rhoOf (h t)) 256 (volume.restrict I.geom.cell) ≤
      ENNReal.ofReal (Cρ * max Bd 0) := by
    refine le_add_self.trans (hρ.trans ?_)
    rw [ENNReal.ofReal_mul hCρ]
    gcongr
  have hρ1fin : eLpNorm (rhoOf (h t)) 1 (volume.restrict I.geom.cell) < ⊤ :=
    (le_self_add.trans_lt (hρ.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hnBfin)))
  have hρ256fin : eLpNorm (rhoOf (h t)) 256 (volume.restrict I.geom.cell) < ⊤ :=
    lt_of_le_of_lt hρfin ENNReal.ofReal_lt_top
  have hρ256R : (eLpNorm (rhoOf (h t)) 256 (volume.restrict I.geom.cell)).toReal ≤ Cρ * max Bd 0 :=
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg hCρ hBp0) hρfin
  have hΔ := hρb hDm hDper
  have hΔsum : eLpNorm (rhoOf (fun z => h t (z.1 + ξ, z.2) - h t z)) 1 (volume.restrict I.geom.cell) +
      eLpNorm (rhoOf (fun z => h t (z.1 + ξ, z.2) - h t z)) 256 (volume.restrict I.geom.cell) ≤
      ENNReal.ofReal (Cρ * (max C1 0 * ‖ξ‖ * t ^ (-(3 / 2 : ℝ)))) := by
    refine hΔ.trans ?_
    rw [ENNReal.ofReal_mul hCρ]
    gcongr
  have hΔfin : eLpNorm (rhoOf (fun z => h t (z.1 + ξ, z.2) - h t z)) 256
      (volume.restrict I.geom.cell) < ⊤ :=
    lt_of_le_of_lt (le_add_self.trans hΔsum) ENNReal.ofReal_lt_top
  have hΔ1fin : eLpNorm (rhoOf (fun z => h t (z.1 + ξ, z.2) - h t z)) 1
      (volume.restrict I.geom.cell) < ⊤ :=
    lt_of_le_of_lt (le_self_add.trans hΔsum) ENNReal.ofReal_lt_top
  have hΔ256R : (eLpNorm (rhoOf (fun z => h t (z.1 + ξ, z.2) - h t z)) 256
      (volume.restrict I.geom.cell)).toReal ≤ Cρ * (max C1 0 * ‖ξ‖ * t ^ (-(3 / 2 : ℝ))) :=
    ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg hCρ (mul_nonneg (mul_nonneg hC1'0 (norm_nonneg _)) (Real.rpow_nonneg ht0.le _)))
      (le_add_self.trans hΔsum)
  have hΔae : ∀ᵐ y ∂(volume.restrict I.geom.cell),
      rhoOf (fun z => h t (z.1 + ξ, z.2) - h t z) y = rhoOf (h t) (y + ξ) - rhoOf (h t) y := by
    filter_upwards [rhoOf_sub_ae I.geom hmt (hm t) hnBtr hnBfin] with y hy
    exact hy
  -- the step lemma
  have hr : 0 < t ^ (3 / 2 : ℝ) / 8 := div_pos (Real.rpow_pos_of_pos ht0 _) (by norm_num)
  have hr8 : t ^ (3 / 2 : ℝ) / 8 ≤ 1 / 8 := by
    have : t ^ (3 / 2 : ℝ) ≤ 1 := Real.rpow_le_one ht0.le htT (by norm_num)
    linarith
  have hS' := hS (t ^ (3 / 2 : ℝ) / 8) hr hr8 (rhoOf (h t))
    (rhoOf (fun z => h t (z.1 + ξ, z.2) - h t z)) ξ x hξ (measurable_rhoOf (hm t))
    (rhoOf_periodic_pos I.geom (hper t)) hρ1fin hρ256fin
    (measurable_rhoOf hDm) hΔ1fin hΔfin hΔae
  have hnC : 0 ≤ Cn * (2 * (t ^ (3 / 2 : ℝ) / 8)) ^ (1 - 3 / (256 : ℝ)) := by
    refine mul_nonneg hCn (Real.rpow_nonneg (by linarith) _)
  have hnF : 0 ≤ ‖ξ‖ * Cf * (t ^ (3 / 2 : ℝ) / 8) ^ (-(3 / 256 : ℝ)) :=
    mul_nonneg (mul_nonneg (norm_nonneg _) hCf) (Real.rpow_nonneg hr.le _)
  have eA := rpow_near_id ht0
  have eB := rpow_far_id ht0
  show ‖kconv I (rhoOf (h t)) (x + ξ) - kconv I (rhoOf (h t)) x‖ ≤ _
  calc ‖kconv I (rhoOf (h t)) (x + ξ) - kconv I (rhoOf (h t)) x‖
      ≤ Cn * (2 * (t ^ (3 / 2 : ℝ) / 8)) ^ (1 - 3 / (256 : ℝ)) *
          (eLpNorm (rhoOf (fun z => h t (z.1 + ξ, z.2) - h t z)) 256
            (volume.restrict I.geom.cell)).toReal +
        ‖ξ‖ * Cf * (t ^ (3 / 2 : ℝ) / 8) ^ (-(3 / 256 : ℝ)) *
          (eLpNorm (rhoOf (h t)) 256 (volume.restrict I.geom.cell)).toReal := hS'
    _ ≤ Cn * (2 * (t ^ (3 / 2 : ℝ) / 8)) ^ (1 - 3 / (256 : ℝ)) *
          (Cρ * (max C1 0 * ‖ξ‖ * t ^ (-(3 / 2 : ℝ)))) +
        ‖ξ‖ * Cf * (t ^ (3 / 2 : ℝ) / 8) ^ (-(3 / 256 : ℝ)) * (Cρ * max Bd 0) :=
        add_le_add (mul_le_mul_of_nonneg_left hΔ256R hnC)
          (mul_le_mul_of_nonneg_left hρ256R hnF)
    _ = (Cn * (1 / 4 : ℝ) ^ (1 - 3 / (256 : ℝ)) * Cρ * max C1 0 +
          Cf * (1 / 8 : ℝ) ^ (-(3 / 256 : ℝ)) * Cρ * max Bd 0) *
          t ^ (-(9 / (2 * 256) : ℝ)) * ‖ξ‖ := by
        have key : Cn * (2 * (t ^ (3 / 2 : ℝ) / 8)) ^ (1 - 3 / (256 : ℝ)) *
            (Cρ * (max C1 0 * ‖ξ‖ * t ^ (-(3 / 2 : ℝ)))) =
            Cn * Cρ * max C1 0 * ‖ξ‖ * ((2 * (t ^ (3 / 2 : ℝ) / 8)) ^ (1 - 3 / (256 : ℝ)) *
              t ^ (-(3 / 2 : ℝ))) := by ring
        have key2 : ‖ξ‖ * Cf * (t ^ (3 / 2 : ℝ) / 8) ^ (-(3 / 256 : ℝ)) * (Cρ * max Bd 0) =
            Cf * Cρ * max Bd 0 * ‖ξ‖ * (t ^ (3 / 2 : ℝ) / 8) ^ (-(3 / 256 : ℝ)) := by ring
        rw [key, key2, eA, eB]
        ring

/-- Lipschitz bound for the field, with a constant uniform in `t ∈ (0, T]`:
`‖E_t(x) - E_t(y)‖ ≤ C t^{-9/512} ‖x - y‖`. -/
theorem lip_bound (I : Interaction) {T : ℝ} (hT : T ∈ Ioc (0 : ℝ) 1) {Bd : ℝ} {h : ℝ → Phase → ℝ}
    (hh : BSolution I.geom T h Bd) (C1 : ℝ)
    (htr : ∀ t ∈ Ioc (0 : ℝ) T, ∀ ξ : Pos,
      normB I.geom (fun z => h t (z.1 + ξ, z.2) - h t z) ≤
        ENNReal.ofReal (C1 * ‖ξ‖ * t ^ (-(3 / 2 : ℝ)))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) T, ∀ x y : Pos,
      ‖fieldOf I h t x - fieldOf I h t y‖ ≤ C * t ^ (-(9 / (2 * 256) : ℝ)) * ‖x - y‖ := by
  obtain ⟨K0, hK0, hstep⟩ := step_time I hT hh C1 htr
  refine ⟨K0, hK0, fun t ht x y => ?_⟩
  have ht0 : 0 < t := ht.1
  have hK : 0 ≤ K0 * t ^ (-(9 / (2 * 256) : ℝ)) :=
    mul_nonneg hK0 (Real.rpow_nonneg ht0.le _)
  have hr : 0 < t ^ (3 / 2 : ℝ) / 8 := div_pos (Real.rpow_pos_of_pos ht0 _) (by norm_num)
  have hL := lipschitz_of_steps (E := fieldOf I h t) hr hK
    (fun x' ξ hξ => hstep t ht x' ξ hξ) y x
  exact hL

end VPFPChaos
