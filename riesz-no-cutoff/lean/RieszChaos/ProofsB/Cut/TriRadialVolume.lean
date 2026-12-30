module

public import RieszChaos.ProofsB.Cut.TriRadial

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped Interval

/-- The singular velocity weight for the mixed triangle in three
dimensions. -/
theorem cut_tri_radial_volume {θ p : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hp : 1 ≤ p) :
    (∫ W : Pos in Metric.closedBall (0 : Pos) 1, max ‖W‖ θ ^ (-4 * p) ∂volume) ≤
      3 * volume.real (Metric.ball (0 : Pos) 1) *
        ((1 / 3 + 1 / (4 * p - 3)) * θ ^ (3 - 4 * p)) := by
  let f := fun y : ℝ => max y θ ^ (-4 * p)
  let F := (Iic (1 : ℝ)).indicator f
  let S := Metric.closedBall (0 : Pos) 1
  have h1 : (∫ W : Pos in S, f ‖W‖ ∂volume) = ∫ W : Pos, F ‖W‖ ∂volume := by
    rw [← integral_indicator Metric.isClosed_closedBall.measurableSet]
    apply integral_congr_ae
    apply ae_of_all
    intro W
    change S.indicator (fun W : Pos => f ‖W‖) W = (Iic (1 : ℝ)).indicator f ‖W‖
    have he : W ∈ S ↔ ‖W‖ ≤ 1 := by simp [S, Metric.mem_closedBall]
    by_cases hW : ‖W‖ ≤ 1
    · rw [indicator_of_mem (he.mpr hW), indicator_of_mem hW]
    · rw [indicator_of_notMem (hW ∘ he.mp), indicator_of_notMem hW]
  have h2 : (∫ y in Ioi (0 : ℝ), y ^ (2 : ℝ) * F y) =
      ∫ y in (0 : ℝ)..1, y ^ 2 * f y := by
    have he : (fun y : ℝ => y ^ (2 : ℝ) * F y) =
        (Iic (1 : ℝ)).indicator (fun y : ℝ => y ^ 2 * f y) := by
      funext y
      by_cases hy : y ∈ Iic (1 : ℝ)
      · simp [F, hy, Real.rpow_two]
      · simp [F, hy]
    rw [he, setIntegral_indicator measurableSet_Iic,
      show Ioi (0 : ℝ) ∩ Iic 1 = Ioc 0 1 from rfl,
      ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  calc
    _ = ∫ W : Pos, F ‖W‖ ∂volume := h1
    _ = 3 * volume.real (Metric.ball (0 : Pos) 1) *
          (∫ y in Ioi (0 : ℝ), y ^ (2 : ℝ) * F y) := SwarmM10.pos_radial_integral (F := F)
    _ ≤ _ := by
      rw [h2]
      exact mul_le_mul_of_nonneg_left (cut_tri_radial_integral hθ hθ1 hp)
        (mul_nonneg (by norm_num) measureReal_nonneg)

end RieszChaos.ProofsB
