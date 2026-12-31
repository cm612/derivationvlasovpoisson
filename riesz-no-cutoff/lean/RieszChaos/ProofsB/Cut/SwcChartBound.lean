module

public import RieszChaos.ProofsB.Cut.SwcChart

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory Function
open scoped ENNReal

set_option maxHeartbeats 550000 in
/-- On the actual one-row good event, the omitted prediction label has a
uniform conditional first moment at the E3 spatial scale. A symbol bound
on the two predicted endpoints enters linearly. -/
theorem cut_swc_good_fiber_restrict (D : CutTrial) (hf : BaseProfile D.α D.T D.g) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
      ∀ i j : Fin N, i ≠ j → ∀ u ∈ Icc 0 (signH D.row N), ∀ Z : Config N,
      ∀ W : Pos → ℝ≥0∞, Measurable W →
      (∀ z, ENNReal.ofReal (D.F N s z) ≤ W (velocity z)) →
      ∀ B : ℝ, 0 ≤ B → signA D.row N + 2 * signRstar D.row N ≤ 1 →
      ∀ G : Set Phase, MeasurableSet G →
      G ⊆ {z : Phase | update Z j z ∈ cut_chart_good D s N} →
      (∀ z ∈ G,
        let zi := predictedPath D.α D.χ D.row D.flow.Φ n s N i j i u (update Z j z)
        let zj := predictedPath D.α D.χ D.row D.flow.Φ n s N i j j u (update Z j z)
        ‖D.a N (flowClamp D.T (s + u)) zi - D.a N (flowClamp D.T (s + u)) zj‖ ≤ B) →
      (∫⁻ z in G, ENNReal.ofReal |cutEta D.χ D.row N u * cut_raw D n N s i j u (update Z j z)|
        ∂vlasovMeasure (D.F N) s) ≤
        ((volume : Measure Pos).withDensity W) univ * (64 *
          (ENNReal.ofReal (4 * B) *
            ENNReal.ofReal ((4 * Real.pi * (2 : ℝ) ^ (1 + (D.row.d : ℝ)) /
              (1 + (D.row.d : ℝ))) * (2 * signRstar D.row N) ^ (1 + (D.row.d : ℝ))))) := by
  filter_upwards [cut_swc_chart_fiber D hf, Filter.eventually_ge_atTop (1 : ℕ)] with N H hN
  intro s hs n hn i j hij u hu Z W hW hD B hB hsmall G hG hsub hsym
  let R := 2 * signRstar D.row N
  let d : ℝ := D.row.d
  let K (y : Pos) := ENNReal.ofReal (4 * B) * cut_tree_radial R d y
  have hK₀ : Measurable (cut_tree_radial R d) :=
    (measurable_norm.pow_const _).ennreal_ofReal.indicator Metric.isOpen_ball.measurableSet
  have hK : Measurable K := measurable_const.mul hK₀
  have hb := H s hs n hn i j hij u hu Z W hW hD K hK
  refine (setLIntegral_mono' hG (fun z hz => cut_swc_raw_radial D n hN hsmall s i j hu.1
    (update Z j z) hB (hsym z hz))).trans ((lintegral_mono'
      (Measure.restrict_mono hsub le_rfl) le_rfl).trans (hb.trans_eq ?_))
  have hR : 0 < R := mul_pos (by norm_num) (signRstar_pos D.row hN)
  have hd : 0 ≤ d := S11.predictionRow_d_nonneg D.hrow
  change _ * (64 * ∫⁻ y, ENNReal.ofReal (4 * B) * cut_tree_radial R d y ∂volume) = _
  rw [lintegral_const_mul _ hK₀, cut_tree_radial_integral hR hd]

/-- On the actual one-row good event, the omitted prediction label has a
uniform conditional first moment at the E3 spatial scale. A symbol bound
on the two predicted endpoints enters linearly. -/
theorem cut_swc_good_fiber_bound (D : CutTrial) (hf : BaseProfile D.α D.T D.g) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
      ∀ i j : Fin N, i ≠ j → ∀ u ∈ Icc 0 (signH D.row N), ∀ Z : Config N,
      ∀ W : Pos → ℝ≥0∞, Measurable W →
      (∀ z, ENNReal.ofReal (D.F N s z) ≤ W (velocity z)) →
      ∀ B : ℝ, 0 ≤ B → signA D.row N + 2 * signRstar D.row N ≤ 1 →
      let G := {z : Phase | update Z j z ∈ cut_chart_good D s N}
      (∀ z ∈ G,
        let zi := predictedPath D.α D.χ D.row D.flow.Φ n s N i j i u (update Z j z)
        let zj := predictedPath D.α D.χ D.row D.flow.Φ n s N i j j u (update Z j z)
        ‖D.a N (flowClamp D.T (s + u)) zi - D.a N (flowClamp D.T (s + u)) zj‖ ≤ B) →
      (∫⁻ z in G, ENNReal.ofReal |cutEta D.χ D.row N u * cut_raw D n N s i j u (update Z j z)|
        ∂vlasovMeasure (D.F N) s) ≤
        ((volume : Measure Pos).withDensity W) univ * (64 *
          (ENNReal.ofReal (4 * B) *
            ENNReal.ofReal ((4 * Real.pi * (2 : ℝ) ^ (1 + (D.row.d : ℝ)) /
              (1 + (D.row.d : ℝ))) * (2 * signRstar D.row N) ^ (1 + (D.row.d : ℝ))))) := by
  filter_upwards [cut_swc_good_fiber_restrict D hf] with N H
  intro s hs n hn i j hij u hu Z W hW hD B hB hsmall G hsym
  have hG : MeasurableSet G := (cut_repeat_good_meas D.hα hf.toC2 D.hχ D.hrow D.flow hs N).preimage
    (measurable_update Z)
  exact H s hs n hn i j hij u hu Z W hW hD B hB hsmall G hG Subset.rfl hsym

end RieszChaos.ProofsB
