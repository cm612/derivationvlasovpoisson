module

public import RieszChaos.ProofsB.Cut.TriRadialVolume

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped ENNReal

/-- The mixed triangle incurs the fourth power of the reciprocal switch
speed. The exact saturation exponent is retained in the volume integral. -/
theorem cut_tri_rho_four_cost {θ p : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hp : 1 ≤ p) :
    (∫⁻ W : Pos in Metric.closedBall (0 : Pos) 1,
        ENNReal.ofReal (s2RhoR θ ‖W‖ ^ (-4 * p)) ∂volume) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (4 * p) * (3 * volume.real (Metric.ball (0 : Pos) 1) *
        ((1 / 3 + 1 / (4 * p - 3)) * θ ^ (3 - 4 * p)))) := by
  let S := Metric.closedBall (0 : Pos) 1
  let f := fun W : Pos => s2RhoR θ ‖W‖ ^ (-4 * p)
  let g := fun W : Pos => max ‖W‖ θ ^ (-4 * p)
  let C := (2 : ℝ) ^ (4 * p)
  have hρc : Continuous (fun W : Pos => s2RhoR θ ‖W‖) := by
    unfold s2RhoR
    have hden : Continuous (fun W : Pos => (1 : ℝ) + ‖W‖ ^ 2) :=
      continuous_const.add (continuous_norm.pow 2)
    exact (((continuous_const.add (continuous_norm.pow 2)).div hden
      (fun W => ne_of_gt (show (0 : ℝ) < 1 + ‖W‖ ^ 2 by positivity)))).sqrt
  have hfc : Continuous f := hρc.rpow_const (fun _ => Or.inl (s2RhoR_pos hθ).ne')
  have hgc : Continuous g := (continuous_norm.max continuous_const).rpow_const
    (fun W => Or.inl (hθ.trans_le (le_max_right ‖W‖ θ)).ne')
  have hfI : IntegrableOn f S volume := hfc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hgI : IntegrableOn (fun W => C * g W) S volume :=
    (continuous_const.mul hgc).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hW (W : Pos) (hW : W ∈ S) : f W ≤ C * g W := by
    have hU : ‖W‖ ≤ 1 := by simpa [S, Metric.mem_closedBall] using hW
    have hρ₁ : θ ≤ s2RhoR θ ‖W‖ := s2RhoR_ge_theta hθ hθ1
    have hρ₂ := s2RhoR_ge_div_sqrt_two (θ := θ) (norm_nonneg W) hU
    have hS2 : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
    have hS0 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have hM : max ‖W‖ θ / 2 ≤ s2RhoR θ ‖W‖ := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      have hh := (div_le_div_of_nonneg_left (norm_nonneg W) hS0 hS2).trans hρ₂
      exact max_le ((div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).1 hh) (by linarith)
    have hM0 : 0 < max ‖W‖ θ := hθ.trans_le (le_max_right _ _)
    have hp' : -4 * p ≤ 0 := by linarith
    calc
      f W ≤ (max ‖W‖ θ / 2) ^ (-4 * p) :=
        Real.rpow_le_rpow_of_nonpos (div_pos hM0 (by norm_num)) hM hp'
      _ = C * g W := by
        dsimp [C, g]
        rw [Real.div_rpow hM0.le (by norm_num), show -4 * p = -(4 * p) by ring,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
  calc
    _ = ENNReal.ofReal (∫ W : Pos in S, f W ∂volume) :=
      (ofReal_integral_eq_lintegral_ofReal hfI
        (ae_of_all _ (fun _ => Real.rpow_nonneg (s2RhoR_pos hθ).le _))).symm
    _ ≤ ENNReal.ofReal (∫ W : Pos in S, C * g W ∂volume) :=
      ENNReal.ofReal_le_ofReal (setIntegral_mono_on hfI hgI Metric.isClosed_closedBall.measurableSet hW)
    _ ≤ _ := by
      rw [integral_const_mul]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (cut_tri_radial_volume hθ hθ1 hp)
        (Real.rpow_nonneg (by norm_num) _))

end RieszChaos.ProofsB
