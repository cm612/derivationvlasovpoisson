module

public import RieszChaos.ProofsB.Cut.SwcWeightedOrdinary

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter Function
open scoped ENNReal

set_option maxHeartbeats 650000 in
theorem cut_swc_restricted_fiber (D : CutTrial) (hf : BaseProfile D.α D.T D.g)
    (hF : ∀ N, D.F N = D.g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
      ∀ i j : Fin N, i ≠ j → ∀ u ∈ Icc 0 (signH D.row N), ∀ Z : Config N,
      ∀ G : Set Phase, MeasurableSet G →
      G ⊆ {z : Phase | update Z j z ∈ cut_chart_good D s N} → ∀ B : ℝ, 0 ≤ B →
      (∀ z ∈ G,
        let zi := predictedPath D.α D.χ D.row D.flow.Φ n s N i j i u (update Z j z)
        let zj := predictedPath D.α D.χ D.row D.flow.Φ n s N i j j u (update Z j z)
        ‖D.a N (flowClamp D.T (s + u)) zi - D.a N (flowClamp D.T (s + u)) zj‖ ≤ B) →
      (∫⁻ z in G, ENNReal.ofReal |cutEta D.χ D.row N u * cut_raw D n N s i j u (update Z j z)|
        ∂vlasovMeasure (D.F N) s) ≤ ENNReal.ofReal
          (C * B * signRstar D.row N ^ (1 + (D.row.d : ℝ))) := by
  obtain ⟨M,hM,hdec⟩ := cut_chart_ordinary_weight D hf hF
  let W := cut_chart_weight M
  let m := ((volume : Measure Pos).withDensity W) univ
  have hm : m ≠ ∞ := by
    let : IsFiniteMeasure ((volume : Measure Pos).withDensity W) := cut_chart_weight_finite M
    exact measure_ne_top _ _
  let d : ℝ := D.row.d
  have hd : 0 ≤ d := S11.predictionRow_d_nonneg D.hrow
  let K : ℝ := 4 * Real.pi * (2 : ℝ) ^ (1+d) / (1+d)
  have hK : 0 ≤ K := by unfold K; positivity [Real.pi_pos]
  let C := m.toReal * 64 * 4 * K * (2 : ℝ) ^ (1+d)
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [cut_swc_good_fiber_restrict D hf, S11.eventually_scale_small D.row D.hrow,
    eventually_ge_atTop (1 : ℕ)] with N H hscale hN
  intro s hs n hn i j hij u hu Z G hG hsub B hB hsym
  have hb := H s hs n hn i j hij u hu Z W (cut_chart_weight_meas M) (hdec N s hs)
    B hB hscale.1 G hG hsub hsym
  refine hb.trans_eq ?_
  have hR : 0 < signRstar D.row N := signRstar_pos D.row hN
  change m * (64 * (ENNReal.ofReal (4 * B) *
    ENNReal.ofReal (K * (2 * signRstar D.row N) ^ (1+d)))) = _
  have h64 : (64 : ℝ≥0∞) = ENNReal.ofReal (64 : ℝ) := by norm_num
  rw [← ENNReal.ofReal_toReal hm, h64,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hR.le]
  unfold C
  ring


set_option maxHeartbeats 650000 in
theorem cut_swc_restricted_weighted_fiber (D : CutTrial) (hf : BaseProfile D.α D.T D.g)
    (hF : ∀ N, D.F N = D.g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
      ∀ i j : Fin N, i ≠ j → ∀ u ∈ Ioc 0 (signH D.row N), ∀ Z : Config N, ∀ ζ : Pos,
      ∀ G : Set Phase, MeasurableSet G →
      G ⊆ {z : Phase | update Z j z ∈ cut_chart_good D s N} → ∀ B : ℝ, 0 ≤ B →
      (∀ z ∈ G,
        let zi := predictedPath D.α D.χ D.row D.flow.Φ n s N i j i u (update Z j z)
        let zj := predictedPath D.α D.χ D.row D.flow.Φ n s N i j j u (update Z j z)
        ‖D.a N (flowClamp D.T (s + u)) zi - D.a N (flowClamp D.T (s + u)) zj‖ ≤ B) →
      (∫⁻ z in G, ENNReal.ofReal (|cutEta D.χ D.row N u *
          cut_raw D n N s i j u (update Z j z)| * ‖rieszKernel D.α (position z-ζ)‖)
        ∂vlasovMeasure (D.F N) s) ≤
        ENNReal.ofReal (C * B * signRstar D.row N ^ (D.row.d : ℝ) *
          (signA D.row N + u) ^ (-1 + (D.row.d : ℝ))) := by
  obtain ⟨C,hC,H⟩ := cut_swc_weighted_actual_restrict D hf
  obtain ⟨A,hA,hdec⟩ := s2_f_velocity_bound hf
  refine ⟨C*A, by positivity, ?_⟩
  filter_upwards [H] with N HN
  intro s hs n hn i j hij u hu Z ζ G hG hsub B hB hsym
  have hs' : s ∈ profileTimeInterval D.T := ⟨hs.1, by linarith [hs.2]⟩
  have hρ : Measurable (D.g s) := (hf.toC2.contDiff_two s hs').continuous.measurable
  have hdec' (z : Phase) : D.g s z ≤ A * (1+‖velocity z‖^2)^(-2:ℝ) := by
    calc
      _ ≤ ‖D.g s z‖ := le_abs_self _
      _ ≤ A * (1+‖velocity z‖^2)^(-4:ℝ) := hdec s hs' z.1 z.2
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by have h := sq_nonneg ‖velocity z‖; linarith : 1 ≤ 1+‖velocity z‖^2) (by norm_num)) hA
  rw [hF N]
  exact HN s hs n hn i j hij u hu Z (D.g s) hρ A hA hdec' B hB ζ G hG hsub hsym


end RieszChaos.ProofsB
