module

public import RieszChaos.ProofsB.Cut.TriMixedScalar
public import RieszChaos.ProofsB.Cut.TriMixedTest
public import RieszChaos.ProofsB.Cut.ForestSwitch

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter
open scoped ENNReal

noncomputable def cut_tube_visit (row : ScalesRow) (N : ℕ) (z : Phase) (v : Pos) : ℝ≥0∞ :=
  ENNReal.ofReal (5400 * signM row N *
    predictionRho row N (signB row N) (velocity z - v) ^ (-2 * predictionP row) *
    (1 + ‖velocity z - v‖))

noncomputable def cut_tube_test (row : ScalesRow) (N : ℕ) (A L V : ℝ)
    (z : Phase) (p : Pos × Pos) : ℝ≥0∞ :=
  cut_tri_mixed_test row N A L V (z,p) * cut_tube_visit row N z p.2

theorem cut_tube_meas (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) (A L V : ℝ) :
    Measurable (fun p : Phase × Pos × Pos => cut_tube_test row N A L V p.1 p.2) := by
  have hw : Measurable (fun p : Phase × Pos × Pos => velocity p.1 - p.2.2) :=
    (measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd)
  have hr : Continuous (fun W : Pos => predictionRho row N (signB row N) W) := by
    simpa only [s2_predictionRho_eq_s2RhoR] using
      cut_tri_saturated_speed_continuous (predictionTheta row N (signB row N))
  exact (cut_tri_mixed_test_measurable row hN A L V).mul
    (((measurable_const.mul ((hr.measurable.comp hw).pow_const _)).mul
      (measurable_const.add hw.norm)).ennreal_ofReal)

noncomputable def cut_tube_cost (row : ScalesRow) (N : ℕ) (A L V : ℝ) (κ M : ℝ≥0∞) : ℝ≥0∞ :=
  let b := signB row N
  let m := signm row N
  let p := predictionP row
  let θ := predictionTheta row N b
  let Q := (2 * A ^ 2 + (L * (4 : ℝ)^p)^2) * cut_tri_scale row N
  let E := (L / m * b)^2
  let C₂ := 3 * volume.real (Metric.ball (0 : Pos) 1) *
    (1 / 3 + (Real.sqrt 2) ^ (2 * p) / (3 - 2 * p))
  let C₄ := (2 : ℝ) ^ (4 * p) * (3 * volume.real (Metric.ball (0 : Pos) 1) *
    (1 / 3 + 1 / (4 * p - 3)))
  let U := 3200 * ((Nat.log 2 N + 3 : ℕ) + V)
  (κ * ENNReal.ofReal (U * (5400 * signM row N)) *
    (κ * (ENNReal.ofReal (2 * Q * C₂) + ENNReal.ofReal (2 * E * C₄ * θ ^ (3 - 4 * p))) +
      ENNReal.ofReal ((1 + V) * ((2 : ℝ)^p)^2 * (Q + E * ((2 : ℝ)^p)^2)) * M))

theorem cut_tube_test_bound {row : ScalesRow} (hr : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    (ν : Measure Pos) [SFinite ν] {κ : ℝ≥0∞} (hν : ν ≤ κ • (volume : Measure Pos))
    {A L V : ℝ} (hA : 0 < A) (hL : 0 ≤ L) (hV : 0 ≤ V) (z : Phase) :
    (∫⁻ p, cut_tube_test row N A L V z p ∂ν.prod ν) ≤ cut_tube_cost row N A L V κ (ν univ) := by
  have H := (cut_tri_mixed_test_integral hr hN (Measure.dirac z) ν hν hA hL hV).trans
    (cut_tri_mixed_scalar hr hN (Measure.dirac z) ν hν (A := A) hL hV)
  change (∫⁻ p, cut_tube_test row N A L V p.1 p.2 ∂(Measure.dirac z).prod (ν.prod ν)) ≤
    cut_tube_cost row N A L V κ (ν univ) * Measure.dirac z univ at H
  rw [lintegral_prod _ (cut_tube_meas row hN A L V).aemeasurable, lintegral_dirac,
    show Measure.dirac z univ = 1 from measure_univ, mul_one] at H
  exact H

end RieszChaos.ProofsB
