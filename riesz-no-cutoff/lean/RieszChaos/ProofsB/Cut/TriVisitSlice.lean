module

public import RieszChaos.ProofsB.Cut.TriGeometry
public import RieszChaos.ProofsB.Sign.SignSwitchMeasure

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped ENNReal

set_option maxHeartbeats 600000 in
/-- Integrate the retained visit in position while keeping its velocity
weight. -/
theorem cut_tri_visit_slice {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) (zi : Phase) (vk : Pos) :
    let W := velocity zi - vk
    (∫⁻ x : Pos, ENNReal.ofReal (switchS row N zi (x, vk)) ∂volume) ≤
      ENNReal.ofReal (5400 * signM row N *
        predictionRho row N (signB row N) W ^ (-2 * predictionP row) * (1 + ‖W‖)) := by
  intro W
  let S := {x : Pos | switchS row N zi (x, vk) = 1}
  let F : Phase × Phase → ℝ := fun p => switchS row N p.1 p.2
  have hF : Measurable F := measurable_switchS row hN
  have hmap : Measurable (fun x : Pos => (zi, (x, vk)) : Pos → Phase × Phase) := by
    refine Measurable.prodMk measurable_const ?_
    exact Measurable.prodMk measurable_id measurable_const
  have hslice : Measurable (fun x : Pos => F (zi, (x, vk))) := hF.comp hmap
  have hmeas : Measurable (fun x : Pos => switchS row N zi (x, vk)) := by
    have heq : (fun x : Pos => switchS row N zi (x, vk)) = fun x : Pos => F (zi, (x, vk)) := rfl
    rwa [heq]
  have hS : MeasurableSet S := hmeas (measurableSet_singleton (1 : ℝ))
  have hI : (fun x : Pos => ENNReal.ofReal (switchS row N zi (x, vk))) =
      S.indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext x
    by_cases h : x ∈ S
    · rw [indicator_of_mem h]
      simp [show switchS row N zi (x, vk) = 1 from h]
    · rw [indicator_of_notMem h]
      have hzero : switchS row N zi (x, vk) = 0 := by
        unfold switchS
        split
        next H => exact (h (by simp [S, switchS, H])).elim
        next _ => rfl
      simp [hzero]
  have hfinite : volume S ≠ ⊤ := by
    let B := predictionRadius row N (signB row N) W
    have hsub : S ⊆ Metric.closedBall (position zi) (3 * B + 3 * signm row N * ‖W‖) := by
      intro x hx
      obtain ⟨τ, hτ, hpos⟩ := cut_tri_switch_relation hN zi (x,vk) hx
      have he : position zi - x = (position zi - x + τ • W) - τ • W := by
        rw [add_sub_cancel_right]
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, he]
      refine (norm_sub_le _ _).trans (add_le_add hpos ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hτ (norm_nonneg _)
    exact ((measure_mono hsub).trans_lt measure_closedBall_lt_top).ne
  rw [hI, lintegral_indicator hS, lintegral_const, one_mul, Measure.restrict_apply_univ]
  rw [← ENNReal.ofReal_toReal hfinite]
  exact ENNReal.ofReal_le_ofReal (switchS_slice_measure_le hrow hN zi vk)

end RieszChaos.ProofsB
