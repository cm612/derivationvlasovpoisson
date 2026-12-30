module

public import RieszChaos.ProofsB.Cut.TriVolume
public import RieszChaos.ProofsB.Cut.TriChart

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped ENNReal

/-- The repeated-edge velocity indicator has the ball mass used by the
two-prediction chart. Restricting the velocity measure to a larger
truncation can only reduce this mass. -/
theorem cut_tri_repeated_mass (ν : Measure Pos) (hν : ν ≤ volume)
    (v : Pos) {h R m C B p : ℝ} (hh : h ∈ Icc (0 : ℝ) 1)
    (hR : 0 ≤ R) (hm : 0 < m) (hRm : R ≤ m) (hC : 0 ≤ C) (hB : 0 ≤ B) :
    let r := 4 * C * (R / m + h ^ 2) + B ^ (1 / (1 + p))
    (∫⁻ W : Pos, (Metric.closedBall v r).indicator (fun _ => (1 : ℝ≥0∞)) W ∂ν) ≤
      ENNReal.ofReal (270 * ((4 * C) ^ 3 * ((R / m) ^ 2 + h ^ 4) + B ^ (3 / (1 + p)))) := by
  intro r
  let S := Metric.closedBall v r
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have hfinite : volume S ≠ ⊤ := measure_closedBall_lt_top.ne
  calc
    _ ≤ ∫⁻ W : Pos, S.indicator (fun _ => (1 : ℝ≥0∞)) W ∂volume :=
      lintegral_mono' hν le_rfl
    _ = ENNReal.ofReal (volume.real S) := by
      rw [lintegral_indicator hS, lintegral_const, one_mul, Measure.restrict_apply_univ]
      exact (ENNReal.ofReal_toReal hfinite).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (cut_tri_repeated_ball_volume v hh hR hm hRm hC hB)

end RieszChaos.ProofsB
