module

public import RieszChaos.ProofsB.Cut.DiscardRowIntegral
public import RieszChaos.ProofsB.Cut.TrpMixture
public import RieszChaos.ProofsB.Cut.TrialTransfer

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory Filter
open scoped ENNReal InnerProductSpace Topology

theorem cut_discard_kernel_meas (D : CutTrial) (N : ℕ) (s : ℝ)
    (ha : Measurable (D.a N s)) {r : ℝ} (hr : 0 < r) :
    Measurable (fun p : Phase × Phase =>
      D.χ (‖position p.1 - position p.2‖ / r) * symbolKernel D.α (D.a N) s p.1 p.2) := by
  let X : Phase × Phase → Pos := fun p => position p.1 - position p.2
  have hm : Measurable X := (measurable_fst.comp measurable_fst).sub
    (measurable_fst.comp measurable_snd)
  have hc : Continuous (fun x : Pos => D.χ (‖x‖ / r)) :=
    D.hχ.contDiffOn.continuousOn.comp_continuous (continuous_norm.div_const _)
      (fun x => div_nonneg (norm_nonneg x) hr.le)
  exact (hc.measurable.comp hm).mul (((ha.comp measurable_fst).sub (ha.comp measurable_snd)).inner
    ((RieszChaos.Proofs.pr_rieszKernel_measurable D.α).comp hm))

theorem cut_discard_slow_meas (D : CutTrial) (N : ℕ) (s : ℝ) (hN : 1 ≤ N)
    (ha : Measurable (D.a N s)) : Measurable (Function.uncurry (cut_discard_slow D N s)) := by
  have hw : Continuous (fun x : Pos => D.χ (‖x‖ / signW D.row N)) :=
    D.hχ.contDiffOn.continuousOn.comp_continuous (continuous_norm.div_const _)
      (fun x => div_nonneg (norm_nonneg x) (lengthScale_pos _ hN).le)
  have hv : Measurable (fun p : Phase × Phase => velocity p.1 - velocity p.2) :=
    (measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd)
  exact (hw.measurable.comp hv).mul
    ((cut_discard_kernel_meas D N s ha (signRstar_pos D.row hN)).sub
      (cut_discard_kernel_meas D N s ha (signA_pos D.row hN)))

theorem cut_discard_pair_of_row_lintegral {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K : Phase → Phase → ℝ} (hK : Measurable (Function.uncurry K))
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ z, (∫⁻ w, ENNReal.ofReal |K z w| ∂μ) ≤ ENNReal.ofReal B) :
    Integrable (Function.uncurry K) (μ.prod μ) ∧
      (∫ p : Phase × Phase, |K p.1 p.2| ∂(μ.prod μ)) ≤ B := by
  have hm : Measurable (fun p : Phase × Phase => ENNReal.ofReal |K p.1 p.2|) := hK.abs.ennreal_ofReal
  have hlim : (∫⁻ p : Phase × Phase, ENNReal.ofReal |K p.1 p.2| ∂(μ.prod μ)) ≤ ENNReal.ofReal B := calc
    _ = ∫⁻ z, ∫⁻ w, ENNReal.ofReal |K z w| ∂μ ∂μ := lintegral_prod _ hm.aemeasurable
    _ ≤ ∫⁻ _ : Phase, ENNReal.ofReal B ∂μ := lintegral_mono h
    _ = _ := by simp
  have hi : Integrable (Function.uncurry K) (μ.prod μ) := by
    refine ⟨hK.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simp only [Real.eNorm_eq_ofReal_abs, Function.uncurry]
    exact hlim.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi,(ENNReal.ofReal_le_ofReal_iff hB).1 ?_⟩
  change ENNReal.ofReal (∫ p, |Function.uncurry K p| ∂(μ.prod μ)) ≤ _
  rw [ofReal_integral_eq_lintegral_ofReal hi.abs (ae_of_all _ fun _ => abs_nonneg _)]
  exact hlim

theorem cut_discard_radial_meas (R d : ℝ) : Measurable (cut_tree_radial R d) :=
  (measurable_norm.pow_const _).ennreal_ofReal.indicator Metric.isOpen_ball.measurableSet

theorem cut_discard_speed_volume {w : ℝ} (hw : 0 ≤ w) :
    ∫⁻ v : Pos, (Metric.ball (0 : Pos) (2*w)).indicator (fun _ => (1 : ℝ≥0∞)) v =
      ENNReal.ofReal ((32 * Real.pi / 3) * w ^ 3) := by
  rw [lintegral_indicator Metric.isOpen_ball.measurableSet, lintegral_const, one_mul,
    Measure.restrict_apply_univ]
  rw [EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem cut_discard_slow_row (D : CutTrial) (N : ℕ) (s : ℝ) (hN : 1 ≤ N)
    (hs : s ∈ Icc 0 D.T) (hR : 2 * signRstar D.row N ≤ 1)
    (hRW : signRstar D.row N ≤ signW D.row N)
    {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L) (ha : Measurable (D.a N s))
    (hd : ∀ z, ENNReal.ofReal (D.F N s z) ≤ cut_chart_weight C (velocity z))
    (hl : ∀ z w, ‖D.a N s z - D.a N s w‖ ≤ L *
      (‖position z - position w‖ + ‖velocity z - velocity w‖)) :
    let μ := vlasovMeasure (D.F N) s
    let d := (D.row.d : ℝ)
    let K := 4 * L * (4 * Real.pi * (2 : ℝ) ^ (1+d) / (1+d)) * C * (32 * Real.pi / 3)
    Measurable (Function.uncurry (cut_discard_slow D N s)) ∧
      Integrable (Function.uncurry (cut_discard_slow D N s)) (μ.prod μ) ∧
      (∫ p : Phase × Phase, |cut_discard_slow D N s p.1 p.2| ∂(μ.prod μ)) ≤
        K * signRstar D.row N ^ (1+d) * signW D.row N ^ 4 := by
  intro μ d K
  let R := signRstar D.row N
  let W := signW D.row N
  have hRp : 0 < R := signRstar_pos D.row hN
  have hWp : 0 < W := lengthScale_pos _ hN
  have hd₀ : 0 ≤ d := by
    dsimp [d]
    rcases D.hrow with h | h <;> norm_num [h, scalesRowSubcritical, scalesRowCoulomb]
  let Rad := cut_tree_radial R d
  let V := (Metric.ball (0 : Pos) (2 * W)).indicator (fun _ => (1 : ℝ≥0∞))
  have hmV : Measurable V := measurable_const.indicator Metric.isOpen_ball.measurableSet
  have hmRad : Measurable Rad := cut_discard_radial_meas R d
  have hmeas := cut_discard_slow_meas D N s hN ha
  let M := K * R^(1+d) * W^4
  have hK : 0 ≤ K := by unfold K; positivity
  have hM : 0 ≤ M := by unfold M; positivity
  let _ : IsProbabilityMeasure μ := D.prob N hN s (profileTimeInterval_subset hs)
  have hbound (z : Phase) : (∫⁻ w, ENNReal.ofReal |cut_discard_slow D N s z w| ∂μ) ≤ ENNReal.ofReal M := by
    calc
      _ ≤ ∫⁻ w, ENNReal.ofReal (4*L*W) *
          (Rad (position z - position w) * V (velocity z - velocity w)) ∂μ := by
        apply lintegral_mono
        intro w
        change ENNReal.ofReal |cut_discard_slow D N s z w| ≤ ENNReal.ofReal (4*L*W) *
          (Rad (position z - position w) * V (velocity z - velocity w))
        rw [mul_comm (Rad _), ← mul_assoc]
        exact cut_discard_slow_radial D N s z w hN hR hRW hL (hl z w)
      _ = ENNReal.ofReal (4*L*W) *
          ∫⁻ w, Rad (position z - position w) * V (velocity z - velocity w) ∂μ :=
        lintegral_const_mul _ (((hmRad.comp (measurable_const.sub measurable_fst))).mul
          (hmV.comp (measurable_const.sub measurable_snd)))
      _ ≤ ENNReal.ofReal (4*L*W) * ((∫⁻ x : Pos, Rad x) *
          (ENNReal.ofReal C * ∫⁻ v : Pos, V v)) :=
        mul_le_mul' le_rfl (cut_discard_row_lintegral_velocity
          (D.meas N hN s (profileTimeInterval_subset hs)) (cut_chart_weight_meas C) hmRad hmV hd
          (cut_chart_weight_bound hC) z)
      _ = _ := by
        change ENNReal.ofReal (4*L*W) * ((∫⁻ x : Pos, cut_tree_radial R d x) *
          (ENNReal.ofReal C * ∫⁻ v : Pos, V v)) = _
        rw [cut_tree_radial_integral hRp hd₀, cut_discard_speed_volume hWp.le,
          ← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp [M,K]
        ring
  exact ⟨hmeas, cut_discard_pair_of_row_lintegral hmeas hM hbound⟩

end RieszChaos.ProofsB
