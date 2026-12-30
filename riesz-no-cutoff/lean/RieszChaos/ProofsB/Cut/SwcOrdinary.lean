module

public import RieszChaos.ProofsB.Cut.SwcChartBound
public import RieszChaos.ProofsB.Cut.ChartDecay
public import RieszChaos.ProofsB.S11DetForce02

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory Function
open scoped ENNReal

set_option maxHeartbeats 500000 in
/-- The ordinary score trial supplies the symbol and density bounds for the
unweighted first moment on the actual one-row good event. -/
theorem cut_swc_ordinary_good_fiber (D : CutTrial) (hf : BaseProfile D.α D.T D.g)
    (hF : ∀ N, D.F N = D.g) (ha : ∀ N, D.a N = velocityScore D.g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
      ∀ i j : Fin N, i ≠ j → ∀ u ∈ Icc 0 (signH D.row N), ∀ Z : Config N,
      let G := {z : Phase | update Z j z ∈ cut_chart_good D s N}
      (∫⁻ z in G, ENNReal.ofReal |cutEta D.χ D.row N u * cut_raw D n N s i j u (update Z j z)|
        ∂vlasovMeasure (D.F N) s) ≤ ENNReal.ofReal
          (C * signRstar D.row N ^ (1 + (D.row.d : ℝ))) := by
  obtain ⟨M,hM,hdec⟩ := cut_chart_ordinary_weight D hf hF
  obtain ⟨L,hL,hLb⟩ := hf.score_boundedLipschitz.bounded
  let W := cut_chart_weight M
  let m := ((volume : Measure Pos).withDensity W) univ
  have hm : m ≠ ∞ := by
    let : IsFiniteMeasure ((volume : Measure Pos).withDensity W) := cut_chart_weight_finite M
    exact measure_ne_top _ _
  let d : ℝ := D.row.d
  have hd : 0 ≤ d := S11.predictionRow_d_nonneg D.hrow
  let K : ℝ := 4 * Real.pi * (2 : ℝ) ^ (1+d) / (1+d)
  have hK : 0 ≤ K := by unfold K; positivity [Real.pi_pos]
  let C := m.toReal * 64 * (4 * (2*L)) * K * (2 : ℝ) ^ (1+d)
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [cut_swc_good_fiber_bound D hf, S11.eventually_scale_small D.row D.hrow,
    eventually_ge_atTop (1 : ℕ)] with N H hscale hN
  intro s hs n hn i j hij u hu Z G
  have hsym (z : Phase) (_hz : z ∈ G) :
      let zi := predictedPath D.α D.χ D.row D.flow.Φ n s N i j i u (update Z j z)
      let zj := predictedPath D.α D.χ D.row D.flow.Φ n s N i j j u (update Z j z)
      ‖D.a N (flowClamp D.T (s + u)) zi - D.a N (flowClamp D.T (s + u)) zj‖ ≤ 2*L := by
    intro zi zj
    rw [ha N]
    refine (norm_sub_le _ _).trans ?_
    have ht := flowClamp_mem D.hT (s+u)
    linarith only [hLb _ ht zi, hLb _ ht zj]
  have hb := H s hs n hn i j hij u hu Z W (cut_chart_weight_meas M) (hdec N s hs)
    (2*L) (by positivity) hscale.1 hsym
  refine hb.trans_eq ?_
  have hR : 0 < signRstar D.row N := signRstar_pos D.row hN
  change m * (64 * (ENNReal.ofReal (4 * (2*L)) *
    ENNReal.ofReal (K * (2 * signRstar D.row N) ^ (1+d)))) = _
  have h64 : (64 : ℝ≥0∞) = ENNReal.ofReal (64 : ℝ) := by norm_num
  rw [← ENNReal.ofReal_toReal hm, h64,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hR.le]
  unfold C
  ring

end RieszChaos.ProofsB
