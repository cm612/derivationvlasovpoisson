module

public import RieszChaos.ProofsB.Cut.ChartStep
public import RieszChaos.ProofsB.S5.S5PositionFactor

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set

/-- Each positive tested iterate integrates its own velocity. -/
theorem cut_swc_tested_position_eq {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (Φ : ℝ → ℝ → Phase → Phase) {n N : ℕ} (s : ℝ)
    (i j : Fin N) (Z : Config N) (t : ℕ) (u : ℝ) :
    let P := testedPath α χ row Φ n s N i j j (t+1)
    position (P u Z) = position (Z j) +
      ∫ r in (0 : ℝ)..u, velocity (P r Z) := by
  intro P
  simp_rw [P, testedPath_succ_eq]
  rfl

set_option maxHeartbeats 400000 in
/-- A velocity error over the whole preceding interval is integrated
with the actual offset, not the window length. -/
theorem cut_swc_position_integral_error {P Q : ℝ → Phase} {u : ℝ} (hu : 0 ≤ u)
    {v : Pos} {B : ℝ} (hB : 0 ≤ B)
    (hP : ContinuousOn P (Icc 0 u)) (hQ : ContinuousOn Q (Icc 0 u))
    (hrep : position (P u - Q u) =
      ∫ r in (0 : ℝ)..u, velocity (P r - Q r))
    (hvel : ∀ r ∈ Icc 0 u, ‖velocity (P r - Q r) - v‖ ≤ B) :
    ‖position (P u - Q u) - u • v‖ ≤ u * B := by
  have hc : ContinuousOn (fun r => velocity (P r - Q r)) (Icc 0 u) :=
    continuous_snd.comp_continuousOn (hP.sub hQ)
  have hi : IntervalIntegrable (fun r => velocity (P r - Q r)) volume 0 u := hc.intervalIntegrable_of_Icc hu
  have hv : (∫ _r in (0 : ℝ)..u, v) = u • v := by
    rw [intervalIntegral.integral_const, sub_zero]
  rw [hrep, ← hv, ← intervalIntegral.integral_sub hi intervalIntegrable_const]
  refine (intervalIntegral.norm_integral_le_integral_norm hu).trans ?_
  have hnorm : IntervalIntegrable (fun r => ‖velocity (P r - Q r) - v‖) volume 0 u :=
    (hc.sub continuousOn_const).norm.intervalIntegrable_of_Icc hu
  calc
    _ ≤ ∫ _r in (0 : ℝ)..u, B :=
      intervalIntegral.integral_mono_on hu hnorm intervalIntegrable_const hvel
    _ = _ := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- Subtract position representations with equal initial positions. -/
theorem cut_swc_position_integral_sub {P Q : ℝ → Phase} {x : Pos} {u : ℝ} (hu : 0 ≤ u)
    (hP : ContinuousOn P (Icc 0 u)) (hQ : ContinuousOn Q (Icc 0 u))
    (hp : position (P u) = x + ∫ r in (0 : ℝ)..u, velocity (P r))
    (hq : position (Q u) = x + ∫ r in (0 : ℝ)..u, velocity (Q r)) :
    position (P u - Q u) = ∫ r in (0 : ℝ)..u, velocity (P r - Q r) := by
  have hPi : IntervalIntegrable (fun r => velocity (P r)) volume 0 u :=
    (continuous_snd.comp_continuousOn hP).intervalIntegrable_of_Icc hu
  have hQi : IntervalIntegrable (fun r => velocity (Q r)) volume 0 u :=
    (continuous_snd.comp_continuousOn hQ).intervalIntegrable_of_Icc hu
  change position (P u) - position (Q u) =
    ∫ r in (0 : ℝ)..u, (velocity (P r) - velocity (Q r))
  rw [hp, hq, intervalIntegral.integral_sub hPi hQi, add_sub_add_left_eq_sub]

end RieszChaos.ProofsB
