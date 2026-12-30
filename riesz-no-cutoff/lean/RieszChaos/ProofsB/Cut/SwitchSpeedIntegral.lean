module

public import RieszChaos.ProofsB.Cut.SwitchSpeed
public import RieszChaos.ProofsB.RieszFlowPotential
public import RieszChaos.ProofsB.Sign.SignSwitchMeasure

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set

/-- The small-relative-velocity part of the force-weighted switch mean is
uniformly integrable down to the scale `θ`. -/
theorem cut_switch_speed_near_integral {p θ : ℝ} (hp : p ≤ 2)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (v : Pos) :
    (∫⁻ w : Pos, ENNReal.ofReal
      (if ‖v - w‖ < θ then θ ^ (-p) * ‖v - w‖⁻¹ else 0)) ≤ ENNReal.ofReal (2 * Real.pi) := by
  let S := Metric.ball (0 : Pos) θ
  let K (W : Pos) := ENNReal.ofReal (θ ^ (-p) * ‖W‖⁻¹)
  have hmK : Measurable K :=
    (measurable_const.mul measurable_norm.inv).ennreal_ofReal
  have hmS : Measurable (S.indicator K) := hmK.indicator Metric.isOpen_ball.measurableSet
  let e := subLeftEquiv v
  have hm := measurePreserving_subLeftEquiv v
  have heq (w : Pos) :
      ENNReal.ofReal (if ‖v - w‖ < θ then θ ^ (-p) * ‖v - w‖⁻¹ else 0) =
        (S.indicator K ∘ e) w := by
    have he : e w = v - w := subLeftEquiv_apply v w
    by_cases h : ‖v - w‖ < θ
    · rw [ite_eq_left h]
      have hS : e w ∈ S := by simpa [S, he, Metric.mem_ball, dist_zero_right] using h
      change _ = S.indicator K (e w)
      rw [indicator_of_mem hS, he]
    · rw [ite_eq_right h]
      have hS : e w ∉ S := by simpa [S, he, Metric.mem_ball, dist_zero_right] using h
      simp only [Function.comp_apply, indicator_of_notMem hS, ENNReal.ofReal_zero]
  have hI : IntegrableOn (fun W : Pos => ‖W‖⁻¹) S volume := by
    simpa only [Real.rpow_neg_one] using
      CoulombCutoff.integrableOn_rpow_norm_ball (s := 1) (by norm_num) hθ
  have hval : (∫ W in S, ‖W‖⁻¹) = 2 * Real.pi * θ ^ (2 : ℝ) := by
    simp_rw [← Real.rpow_neg_one]
    rw [CoulombCutoff.integral_rpow_norm_ball (s := 1) (by norm_num) hθ]
    norm_num <;> ring
  have ht : 0 ≤ θ ^ (-p) := Real.rpow_nonneg hθ.le _
  calc
    _ = ∫⁻ w : Pos, (S.indicator K ∘ e) w := lintegral_congr heq
    _ = ∫⁻ W : Pos, S.indicator K W := hm.lintegral_comp hmS
    _ = ∫⁻ W in S, K W := lintegral_indicator Metric.isOpen_ball.measurableSet K
    _ = ENNReal.ofReal (θ ^ (-p) * (∫ W in S, ‖W‖⁻¹)) := by
      dsimp only [K]
      rw [← ofReal_integral_eq_lintegral_ofReal (hI.const_mul _)
        (ae_of_all _ fun W => mul_nonneg ht (inv_nonneg.mpr (norm_nonneg W))),
        integral_const_mul]
    _ ≤ _ := by
      rw [hval]
      apply ENNReal.ofReal_le_ofReal
      have he : θ ^ (-p) * (2 * Real.pi * θ ^ (2 : ℝ)) =
          2 * Real.pi * θ ^ (2 - p) := by
        calc
          _ = (2 * Real.pi) * (θ ^ (-p) * θ ^ (2 : ℝ)) := by ring
          _ = _ := by rw [← Real.rpow_add hθ] <;> congr 1 <;> ring
      rw [he]
      exact mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one hθ.le hθ1 (by linarith))

end RieszChaos.ProofsB
