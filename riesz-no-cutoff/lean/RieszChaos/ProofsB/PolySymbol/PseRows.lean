module

public import RieszChaos.ProofsB.Cut.SymbolRows
public import RieszChaos.ProofsB.PolySymbol.PseWeight

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set RieszChaos.Proofs
open scoped ENNReal

theorem pse_symbol_meas {a : ℝ → Phase → Pos} {s : ℝ} (ha : Measurable (a s)) :
    Measurable (Function.uncurry (symbolKernel 2 a s)) := by
  exact ((ha.comp measurable_fst).sub (ha.comp measurable_snd)).inner
    ((pr_rieszKernel_measurable 2).comp
      ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)))

set_option maxHeartbeats 630000 in
/-- Keep the coefficient of the growth bound explicit. The same row
estimate then applies to a remainder with a decaying coefficient. -/
theorem pse_symbol_first (D : CutTrial)
    (hmix : CutMixture D.α D.T D.g D.flow.Φ D.F) (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ N : ℕ, 1 ≤ N → ∀ (a : ℝ → Phase → Pos) (M : ℝ), 0 ≤ M →
      (∀ t ∈ profileTimeInterval D.T, Measurable (a t)) →
      (∀ t ∈ profileTimeInterval D.T, ∀ z w : Phase,
        ‖a t z - a t w‖ ≤ M * japaneseBracket z ^ k * japaneseBracket w ^ k) →
      ∀ s ∈ profileTimeInterval D.T,
      let μ := vlasovMeasure (D.F N) s
      (∀ z, Integrable (symbolKernel 2 a s z) μ) ∧
      Integrable (Function.uncurry (symbolKernel 2 a s)) (μ.prod μ) ∧
      (∫ p : Phase × Phase, |symbolKernel 2 a s p.1 p.2| ∂(μ.prod μ)) ≤ M * A := by
  obtain ⟨C,hC,hweight⟩ := pse_polynomial_weight D hmix k
  obtain ⟨G,hG,hGi⟩ := cut_asm_mix_bracket_moment D hmix k
  obtain ⟨_,_,hDensity⟩ := cut_mix_density_bracket D hmix 0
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
  let L : ℝ := 4 * Real.pi * (2:ℝ)^(1+(0:ℝ)) / (1+0) * (1:ℝ)^(1+(0:ℝ))
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨(L*c+G)*G,by positivity,?_⟩
  intro N hN a M hM ha hSym s hs μ
  let _ : IsProbabilityMeasure μ := D.prob N hN s hs
  have hf₀ (z : Phase) : 0 ≤ D.F N s z := (hDensity N s hs z).1
  have hgm : Integrable g μ := (hGi N hN s hs).1
  have hm := pse_symbol_meas (ha s hs)
  let B := M*(L*c+G)
  have hB : 0 ≤ B := by unfold B; positivity
  have hrow (z : Phase) : Integrable (symbolKernel 2 a s z) μ ∧
      (∫ w, |symbolKernel 2 a s z w| ∂μ) ≤ B*g z := by
    have hgz := hg₀ z
    apply cut_discard_row_abs_integrable
      (hm.comp (measurable_const.prodMk measurable_id)) (mul_nonneg hB hgz)
    let U := cut_tree_radial 1 0
    have hU : Measurable U := cut_discard_radial_meas _ _
    have hn := cut_source_weighted_row (f := D.F N) (s := s)
      (D.meas N hN s hs) hf₀
      hg hW hU (V := fun _ => 1) measurable_const (hweight N s hs) z
    simp only [mul_one] at hn
    have hu : (∫⁻ y : Pos, U y) = ENNReal.ofReal L := cut_tree_radial_integral one_pos le_rfl
    have hfar : (∫⁻ w, ENNReal.ofReal (g w) ∂μ) ≤ ENNReal.ofReal G := by
      rw [← ofReal_integral_eq_lintegral_ofReal hgm (ae_of_all _ hg₀)]
      exact ENNReal.ofReal_le_ofReal (hGi N hN s hs).2
    let R := fun w => ENNReal.ofReal (g w) * U (position z-position w)
    have hr : Measurable R := hg.ennreal_ofReal.mul (hU.comp (measurable_const.sub measurable_fst))
    have hb : (∫⁻ w, R w ∂μ) ≤ ENNReal.ofReal L * ENNReal.ofReal c := by
      rw [hu] at hn
      exact hn.trans (mul_le_mul' le_rfl hci)
    calc
      _ ≤ ∫⁻ w, ENNReal.ofReal (M*g z) * (R w + ENNReal.ofReal (g w)) ∂μ := by
        refine lintegral_mono fun w => ?_
        have hw := hg₀ w
        have hle : |symbolKernel 2 a s z w| ≤ (M*g z*g w)*‖rieszKernel 2 (position z-position w)‖ :=
          (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (hSym s hs z w) (norm_nonneg _))
        refine (ENNReal.ofReal_le_ofReal hle).trans ?_
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),mul_assoc]
        refine mul_le_mul' le_rfl ?_
        simpa only [R,U,mul_add,mul_one] using
          mul_le_mul' (le_refl (ENNReal.ofReal (g w))) (cut_symbol_radial (position z-position w))
      _ ≤ ENNReal.ofReal (M*g z) * (ENNReal.ofReal L * ENNReal.ofReal c + ENNReal.ofReal G) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left hr]
        exact mul_le_mul' le_rfl (add_le_add hb hfar)
      _ = _ := by
        rw [← ENNReal.ofReal_mul hL, ← ENNReal.ofReal_add (by positivity) hG,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        unfold B
        ring
  have hi : Integrable (Function.uncurry (symbolKernel 2 a s)) (μ.prod μ) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).2
    refine ⟨ae_of_all _ fun z => (hrow z).1, ?_⟩
    apply (hgm.const_mul B).mono'
    · exact hm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
    · refine ae_of_all _ fun z => ?_
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact (hrow z).2
  refine ⟨fun z => (hrow z).1,hi,?_⟩
  change (∫ p, |Function.uncurry (symbolKernel 2 a s) p| ∂(μ.prod μ)) ≤ _
  rw [integral_prod _ hi.abs]
  refine (integral_mono hi.abs.integral_prod_left (hgm.const_mul B)
    (fun z => (hrow z).2)).trans ?_
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (hGi N hN s hs).2 hB).trans_eq (mul_assoc M _ _)

theorem pse_symbol_rows (D : CutTrial)
    (hmix : CutMixture D.α D.T D.g D.flow.Φ D.F)
    {N : ℕ} (hN : 1 ≤ N)
    {a : ℝ → Phase → Pos} {k : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ t ∈ profileTimeInterval D.T, Measurable (a t))
    (hSym : ∀ t ∈ profileTimeInterval D.T, ∀ z w : Phase,
      ‖a t z - a t w‖ ≤ M * japaneseBracket z ^ k * japaneseBracket w ^ k)
    {s : ℝ} (hs : s ∈ profileTimeInterval D.T) :
    let μ := vlasovMeasure (D.F N) s
    (∀ z, Integrable (symbolKernel 2 a s z) μ) ∧
    Integrable (Function.uncurry (symbolKernel 2 a s)) (μ.prod μ) := by
  obtain ⟨_,_,h⟩ := pse_symbol_first D hmix k
  obtain ⟨hi,hj,_⟩ := h N hN a M hM ha hSym s hs
  exact ⟨hi,hj⟩

#print axioms pse_symbol_meas
#print axioms pse_symbol_first
#print axioms pse_symbol_rows

end RieszChaos.ProofsB
