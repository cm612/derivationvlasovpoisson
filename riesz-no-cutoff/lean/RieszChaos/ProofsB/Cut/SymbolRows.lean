module

public import RieszChaos.ProofsB.Cut.DiscardPolynomial
public import RieszChaos.ProofsB.Cut.SymbolCenter

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set RieszChaos.Proofs
open scoped ENNReal

theorem cut_symbol_meas {T : ℝ} {a : ℝ → Phase → Pos} (ha : UniformPolynomialSymbolBounds T a)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    Measurable (Function.uncurry (symbolKernel 2 a s)) := by
  have hm := (ha.smooth s hs).continuous.measurable
  exact ((hm.comp measurable_fst).sub (hm.comp measurable_snd)).inner
    ((pr_rieszKernel_measurable 2).comp
      ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)))

theorem cut_symbol_symm (a : ℝ → Phase → Pos) (s : ℝ) (z w : Phase) :
    symbolKernel 2 a s z w = symbolKernel 2 a s w z := by
  unfold symbolKernel
  rw [← neg_sub (a s w) (a s z), ← neg_sub (position w) (position z),
    rieszKernel_neg, inner_neg_left, inner_neg_right, neg_neg]

theorem cut_symbol_radial (y : Pos) :
    ENNReal.ofReal ‖rieszKernel 2 y‖ ≤ cut_tree_radial 1 0 y + 1 := by
  by_cases h : y = 0
  · simp [h,rieszKernel_zero]
  rw [norm_rieszKernel 2 h]
  by_cases hy : y ∈ Metric.ball (0:Pos) (2 * 1)
  · unfold cut_tree_radial
    rw [indicator_of_mem hy,add_zero]
    exact le_self_add
  · have ht : 1 ≤ ‖y‖ := by
      simp only [Metric.mem_ball,dist_zero_right,not_lt] at hy
      linarith
    refine le_trans ?_ le_add_self
    exact ENNReal.ofReal_le_one.mpr (Real.rpow_le_one_of_one_le_of_nonpos ht (by norm_num))

set_option maxHeartbeats 630000 in
theorem cut_symbol_rows {T : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseProfile 2 T f)
    {a : ℝ → Phase → Pos} (ha : UniformPolynomialSymbolBounds T a)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    let μ := vlasovMeasure f s
    (∀ z, Integrable (symbolKernel 2 a s z) μ) ∧
    Integrable (Function.uncurry (symbolKernel 2 a s)) (μ.prod μ) := by
  intro μ
  obtain ⟨k,M,_,hM,_,hSym⟩ := cut_discard_symbol_weight ha
  obtain ⟨C,hC,hweight⟩ := cut_source_polynomial_weight hf k
  obtain ⟨G,hG,hGi⟩ := cut_repeat_sym_mark_moment hf k
  let g := fun z => japaneseBracket z ^ k
  let W := cut_chart_weight C
  let c := (∫⁻ v : Pos, W v).toReal
  have hg : Measurable g := by
    apply Continuous.measurable
    unfold g japaneseBracket phaseNormSq
    fun_prop
  have hg₀ (z : Phase) : 0 ≤ g z := pow_nonneg (japaneseBracket_pos z).le _
  have hW : Measurable W := cut_chart_weight_meas C
  have hwf : (∫⁻ v : Pos, W v) < ⊤ := by
    let _ := cut_chart_weight_finite C
    have h := measure_lt_top ((volume : Measure Pos).withDensity W) univ
    simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using h
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  have hci : (∫⁻ v : Pos, W v) ≤ ENNReal.ofReal c := (ENNReal.ofReal_toReal hwf.ne).ge
  have hgm : Integrable g μ := cut_repeat_sym_mark_integrable hf hs k
  have hm := cut_symbol_meas ha hs
  let L : ℝ := 4 * Real.pi * (2:ℝ)^(1+(0:ℝ)) / (1+0) * (1:ℝ)^(1+(0:ℝ))
  have hL : 0 ≤ L := by unfold L; positivity
  let B := 2*M*(L*c+G)
  have hB : 0 ≤ B := by unfold B; positivity
  have hrow (z : Phase) : Integrable (symbolKernel 2 a s z) μ ∧
      (∫ w, |symbolKernel 2 a s z w| ∂μ) ≤ B*g z := by
    have hgz := hg₀ z
    apply cut_discard_row_abs_integrable
      (hm.comp (measurable_const.prodMk measurable_id)) (mul_nonneg hB hgz)
    let U := cut_tree_radial 1 0
    have hU : Measurable U := cut_discard_radial_meas _ _
    have hn := cut_source_weighted_row (f := f) (s := s)
      (hf.schwartz.contDiff s hs).continuous.measurable (fun z => (hf.positive s hs z).le)
      hg hW hU (V := fun _ => 1) measurable_const (hweight s hs) z
    simp only [mul_one] at hn
    have hu : (∫⁻ y : Pos, U y) = ENNReal.ofReal L := cut_tree_radial_integral one_pos le_rfl
    have hfar : (∫⁻ w, ENNReal.ofReal (g w) ∂μ) ≤ ENNReal.ofReal G := by
      rw [← ofReal_integral_eq_lintegral_ofReal hgm (ae_of_all _ hg₀)]
      exact ENNReal.ofReal_le_ofReal (hGi s hs)
    let R := fun w => ENNReal.ofReal (g w) * U (position z-position w)
    have hr : Measurable R := hg.ennreal_ofReal.mul (hU.comp (measurable_const.sub measurable_fst))
    have hb : (∫⁻ w, R w ∂μ) ≤ ENNReal.ofReal L * ENNReal.ofReal c := by
      rw [hu] at hn
      exact hn.trans (mul_le_mul' le_rfl hci)
    calc
      _ ≤ ∫⁻ w, ENNReal.ofReal (2*M*g z) * (R w + ENNReal.ofReal (g w)) ∂μ := by
        refine lintegral_mono fun w => ?_
        have hw := hg₀ w
        have hle : |symbolKernel 2 a s z w| ≤ (2*M*g z*g w)*‖rieszKernel 2 (position z-position w)‖ :=
          (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (hSym s hs z w).2.1 (norm_nonneg _))
        refine (ENNReal.ofReal_le_ofReal hle).trans ?_
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),mul_assoc]
        refine mul_le_mul' le_rfl ?_
        simpa only [R,U,mul_add,mul_one] using
          mul_le_mul' (le_refl (ENNReal.ofReal (g w))) (cut_symbol_radial (position z-position w))
      _ ≤ ENNReal.ofReal (2*M*g z) * (ENNReal.ofReal L * ENNReal.ofReal c + ENNReal.ofReal G) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left hr]
        exact mul_le_mul' le_rfl (add_le_add hb hfar)
      _ = _ := by
        rw [← ENNReal.ofReal_mul hL, ← ENNReal.ofReal_add (by positivity) hG,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        unfold B
        ring
  refine ⟨fun z => (hrow z).1, (integrable_prod_iff hm.aestronglyMeasurable).2
    ⟨ae_of_all _ fun z => (hrow z).1, ?_⟩⟩
  apply (hgm.const_mul B).mono'
  · exact hm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
  · refine ae_of_all _ fun z => ?_
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (hrow z).2

end RieszChaos.ProofsB
