module

public import RieszChaos.ProofsB.Cut.SwcPred
public import RieszChaos.ProofsB.Cut.ChartResample

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set Function
open scoped ENNReal InnerProductSpace

/-- The gated prediction admits an unregularized radial upper bound,
including at zero relative position where the physical force vanishes. -/
theorem cut_swc_raw_radial (D : CutTrial) (n : ℕ) {N : ℕ} (hN : 1 ≤ N)
    (hsmall : signA D.row N + 2 * signRstar D.row N ≤ 1)
    (s : ℝ) (i j : Fin N) {u : ℝ} (hu : 0 ≤ u) (Z : Config N) {B : ℝ} (hB : 0 ≤ B) :
    let zi := predictedPath D.α D.χ D.row D.flow.Φ n s N i j i u Z
    let zj := predictedPath D.α D.χ D.row D.flow.Φ n s N i j j u Z
    ‖D.a N (flowClamp D.T (s + u)) zi - D.a N (flowClamp D.T (s + u)) zj‖ ≤ B →
    ENNReal.ofReal |cutEta D.χ D.row N u * cut_raw D n N s i j u Z| ≤
      ENNReal.ofReal (4 * B) *
        cut_tree_radial (2 * signRstar D.row N) D.row.d (cut_tree_position D n N s i j u Z) := by
  intro zi zj hsym
  let Y := cut_tree_position D n N s i j u Z
  let R := signRstar D.row N
  have hR : 0 < R := signRstar_pos D.row hN
  have hB4 : 0 ≤ 4 * B := by positivity
  by_cases hy : Y = 0
  · have hzero : cut_raw D n N s i j u Z = 0 := by
      unfold cut_raw cutPredictedSymbol
      change ⟪_, predictionForce D.α D.χ D.row N Y⟫_ℝ * _ = _
      simp [hy, predictionForce, rieszKernel_zero]
    simp [hzero]
  have hk := cut_swc_pred_k2 D n hN hsmall s i j hu Z hB hsym
  change |cutEta _ _ _ _ * cut_raw _ _ _ _ _ _ _ _| ≤ (4 * B) * S11.truncKernel _ _ 2 Y at hk
  refine (ENNReal.ofReal_le_ofReal hk).trans ?_
  rw [ENNReal.ofReal_mul hB4]
  apply mul_le_mul_of_nonneg_left _ bot_le
  by_cases hb : ‖Y‖ ≤ 2 * R
  · have hm : Y ∈ Metric.ball (0 : Pos) (2 * (2 * R)) := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    rw [cut_tree_radial, indicator_of_mem hm, S11.truncKernel, ite_eq_left hb, mul_one]
    have hα : -2 + (D.row.d : ℝ) ≤ 0 := by
      linarith [S11.predictionRow_d_lt_half D.hrow]
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hy)
        (le_add_of_nonneg_left (signA_pos D.row hN).le) hα)
  · rw [S11.truncKernel, ite_eq_right hb, mul_zero, ENNReal.ofReal_zero]
    exact bot_le

set_option maxHeartbeats 550000 in
/-- Conditional one-row fibre integration of any radial majorant.
The original sampling density enters only through its velocity envelope. -/
theorem cut_swc_chart_fiber (D : CutTrial) (hf : BaseProfile D.α D.T D.g) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
      ∀ i j : Fin N, i ≠ j → ∀ u ∈ Icc 0 (signH D.row N), ∀ Z : Config N,
      ∀ W : Pos → ℝ≥0∞, Measurable W →
      (∀ z, ENNReal.ofReal (D.F N s z) ≤ W (velocity z)) →
      ∀ K : Pos → ℝ≥0∞, Measurable K →
      let G := {z : Phase | update Z j z ∈ cut_chart_good D s N}
      (∫⁻ z in G, K (cut_tree_position D n N s i j u (update Z j z))
        ∂vlasovMeasure (D.F N) s) ≤
        ((volume : Measure Pos).withDensity W) univ * (64 * ∫⁻ y, K y ∂volume) := by
  filter_upwards [cut_chart_spatial D hf, Filter.eventually_ge_atTop (1 : ℕ)] with N H hN
  intro s hs n hn i j hij u hu Z W hW hD K hK G
  have hs' : s ∈ profileTimeInterval D.T := ⟨hs.1, by linarith [hs.2]⟩
  let U := update Z j
  have hU : Measurable U := measurable_update Z
  have hG : MeasurableSet G := (cut_repeat_good_meas D.hα hf.toC2 D.hχ D.hrow D.flow hs N).preimage hU
  let Y := cut_tree_position D n N s i j u
  have hY : Measurable Y := cut_chart_Y_meas D n N s i j u
  let F := G.indicator (fun z => K (Y (U z)))
  have hF : Measurable F := (hK.comp (hY.comp hU)).indicator hG
  rw [← lintegral_indicator hG]
  refine (cut_chart_velocity (D.meas N hN s hs') hW hD hF).trans ?_
  rw [mul_comm, ← lintegral_const]
  apply lintegral_mono
  intro v
  let A (x : Pos) := U (x,v)
  have hA : Measurable A := hU.comp (measurable_id.prodMk measurable_const)
  have hGv : MeasurableSet (A ⁻¹' cut_chart_good D s N) :=
    (cut_repeat_good_meas D.hα hf.toC2 D.hχ D.hrow D.flow hs N).preimage hA
  have hident : (fun x : Pos => F (x,v)) =
      (A ⁻¹' cut_chart_good D s N).indicator (fun x => K (Y (A x))) := rfl
  change (∫⁻ x : Pos, F (x,v) ∂volume) ≤ 64 * ∫⁻ y, K y ∂volume
  have hYA : Measurable (fun x : Pos => Y (A x)) := hY.comp hA
  rw [hident, lintegral_indicator hGv, ← lintegral_map hK hYA,
    ← smul_eq_mul, ← lintegral_smul_measure]
  exact lintegral_mono' (H s hs n hn i j hij u hu Z v) le_rfl

end RieszChaos.ProofsB
