module

public import RieszChaos.ProofsB.Cut.TriRhoCost

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped ENNReal

theorem cut_tri_saturated_speed_continuous (θ : ℝ) :
    Continuous (fun W : Pos => s2RhoR θ ‖W‖) := by
  unfold s2RhoR
  have hden : Continuous (fun W : Pos => (1 : ℝ) + ‖W‖ ^ 2) :=
    continuous_const.add (continuous_norm.pow 2)
  exact (((continuous_const.add (continuous_norm.pow 2)).div hden
    (fun W => ne_of_gt (show (0 : ℝ) < 1 + ‖W‖ ^ 2 by positivity)))).sqrt

/-- Uniform mass of the retained switch velocity weight before the additional
tube-radius term. -/
theorem cut_tri_speed_two_cost {θ p : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hp : 0 ≤ p) (hp3 : 2 * p < 3) :
    (∫⁻ W : Pos in Metric.closedBall (0 : Pos) 1,
      ENNReal.ofReal (s2RhoR θ ‖W‖ ^ (-2 * p)) ∂volume) ≤
      ENNReal.ofReal (3 * volume.real (Metric.ball (0 : Pos) 1) *
        (1 / 3 + (Real.sqrt 2) ^ (2 * p) / (3 - 2 * p))) := by
  let S := Metric.closedBall (0 : Pos) 1
  let f := fun W : Pos => s2RhoR θ ‖W‖ ^ (-2 * p)
  have hf : Continuous f := (cut_tri_saturated_speed_continuous θ).rpow_const
    (fun _ => Or.inl (s2RhoR_pos hθ).ne')
  have hfI : IntegrableOn f S volume := hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  change (∫⁻ W in S, ENNReal.ofReal (f W) ∂volume) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hfI
      (ae_of_all _ (fun _ => Real.rpow_nonneg (s2RhoR_pos hθ).le _)),
    ← integral_indicator Metric.isClosed_closedBall.measurableSet]
  exact ENNReal.ofReal_le_ofReal (by
    simpa only [f, S, show -2 * p = -(2 * p) by ring] using
      s2_speed_ball_integral_le hθ hθ1 (by positivity : 0 ≤ 2 * p) hp3)

/-- Integrate both the base tube estimate and the extra squared radius of
the retained visit. The latter is the only fourth inverse-speed term. -/
theorem cut_tri_retained_weight {θ p Q D : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hp : 1 ≤ p) (hp3 : 2 * p < 3) (hQ : 0 ≤ Q) (hD : 0 ≤ D) :
    let C₂ := 3 * volume.real (Metric.ball (0 : Pos) 1) *
      (1 / 3 + (Real.sqrt 2) ^ (2 * p) / (3 - 2 * p))
    let C₄ := (2 : ℝ) ^ (4 * p) * (3 * volume.real (Metric.ball (0 : Pos) 1) *
      (1 / 3 + 1 / (4 * p - 3)))
    (∫⁻ W : Pos in Metric.closedBall (0 : Pos) 1,
      ENNReal.ofReal ((1 + ‖W‖) * s2RhoR θ ‖W‖ ^ (-2 * p) *
        (Q + D * s2RhoR θ ‖W‖ ^ (-2 * p))) ∂volume) ≤
      ENNReal.ofReal (2 * Q * C₂) + ENNReal.ofReal (2 * D * C₄ * θ ^ (3 - 4 * p)) := by
  intro C₂ C₄
  let S := Metric.closedBall (0 : Pos) 1
  let f := fun W : Pos => s2RhoR θ ‖W‖ ^ (-2 * p)
  let g := fun W : Pos => s2RhoR θ ‖W‖ ^ (-4 * p)
  have hf (W) : 0 ≤ f W := Real.rpow_nonneg (s2RhoR_pos hθ).le _
  have hg (W) : 0 ≤ g W := Real.rpow_nonneg (s2RhoR_pos hθ).le _
  have hfg (W) : f W * f W = g W := by
    dsimp [f,g]
    rw [← Real.rpow_add (s2RhoR_pos hθ)]
    ring_nf
  have hmeas (a : ℝ) : Measurable (fun W : Pos => ENNReal.ofReal (s2RhoR θ ‖W‖ ^ a)) :=
    ((cut_tri_saturated_speed_continuous θ).rpow_const
      (fun _ => Or.inl (s2RhoR_pos hθ).ne')).measurable.ennreal_ofReal
  calc
    _ ≤ ∫⁻ W in S, ENNReal.ofReal (2 * Q) * ENNReal.ofReal (f W) +
        ENNReal.ofReal (2 * D) * ENNReal.ofReal (g W) ∂volume := by
      apply lintegral_mono_ae
      apply (ae_restrict_iff' Metric.isClosed_closedBall.measurableSet).2
      apply ae_of_all
      intro W hW
      have hw : ‖W‖ ≤ 1 := by simpa [S, Metric.mem_closedBall] using hW
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Q), ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * D),
        ← ENNReal.ofReal_add (mul_nonneg (by positivity) (hf W)) (mul_nonneg (by positivity) (hg W))]
      apply ENNReal.ofReal_le_ofReal
      change (1 + ‖W‖) * f W * (Q + D * f W) ≤ _
      rw [mul_assoc]
      have hd := mul_nonneg (hf W) (add_nonneg hQ (mul_nonneg hD (hf W)))
      refine (mul_le_mul_of_nonneg_right (show 1 + ‖W‖ ≤ 2 by linarith) hd).trans_eq ?_
      calc
        _ = 2 * Q * f W + 2 * D * (f W * f W) := by ring
        _ = _ := by rw [hfg]
    _ ≤ _ := by
      have hfM : Measurable (fun W : Pos => ENNReal.ofReal (f W)) := hmeas _
      have hgM : Measurable (fun W : Pos => ENNReal.ofReal (g W)) := hmeas _
      have hFirst : Measurable (fun W : Pos => ENNReal.ofReal (2 * Q) * ENNReal.ofReal (f W)) :=
        measurable_const.mul hfM
      rw [lintegral_add_left hFirst, lintegral_const_mul _ hfM, lintegral_const_mul _ hgM]
      have h₂ := cut_tri_speed_two_cost hθ hθ1 (by linarith : 0 ≤ p) hp3
      have h₄ := cut_tri_rho_four_cost hθ hθ1 hp
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Q)]
      have hx : 2 * D * C₄ * θ ^ (3 - 4 * p) = (2 * D) * (C₄ * θ ^ (3 - 4 * p)) := by ring
      rw [hx, ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * D)]
      refine add_le_add (mul_le_mul' le_rfl h₂) (mul_le_mul' le_rfl (h₄.trans_eq ?_))
      dsimp [C₄]
      congr 1
      ring

end RieszChaos.ProofsB
