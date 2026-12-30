module

public import RieszChaos.ProofsB.VarSup.EncounterVolume

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Metric Set
open scoped ENNReal

/-- A bounded pushforward density for the predicted relative position
gives the fixed-offset ball probability. The bounded-density input must
hold at the shell scale, including below the comparison error. -/
theorem cut_repeat_chart_ball_conditional {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : Ω → Pos} (hY : Measurable Y)
    {C r : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hchart : μ.map Y ≤ ENNReal.ofReal C • (volume : Measure Pos)) :
    μ.real {ω | ‖Y ω‖ ≤ r} ≤ C * varSupW * r ^ 3 := by
  let B := closedBall (0 : Pos) r
  have hset : {ω | ‖Y ω‖ ≤ r} = Y ⁻¹' B := by
    ext ω
    simp [B, mem_closedBall, dist_zero_right]
  have h := hchart B
  rw [Measure.map_apply hY isClosed_closedBall.measurableSet, Measure.smul_apply,
    smul_eq_mul, varSup_volume_closedBall 0 hr, ← ENNReal.ofReal_mul hC] at h
  rw [hset, measureReal_def]
  have hfin : ENNReal.ofReal (C * (r ^ 3 * varSupW)) ≠ ⊤ := ENNReal.ofReal_ne_top
  calc
    _ ≤ (ENNReal.ofReal (C * (r ^ 3 * varSupW))).toReal := ENNReal.toReal_mono hfin h
    _ = _ := by
      rw [ENNReal.toReal_ofReal (by positivity [varSupW_pos])]
      ring

end RieszChaos.ProofsB
