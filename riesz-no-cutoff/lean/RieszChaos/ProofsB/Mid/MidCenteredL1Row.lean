module
public import RieszChaos.ProofsB.Mid.MidN8DominatedTripleSum
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
/-- First rows survive exact source centering with at most factor two,
without a bounded kernel or a lost power of particle number. -/
theorem mid_centered_L1_row {μ : Measure Phase} [IsProbabilityMeasure μ]
    (U : Phase → Phase → Pos) (hUm : Measurable (Function.uncurry U))
    (D : ℝ≥0∞) (hD : D ≠ ⊤) (hU : ∀ i, ∫⁻ k, ENNReal.ofReal ‖U i k‖ ∂μ ≤ D) :
    let m (i : Phase) := ∫ k,U i k ∂μ
    let R (i k : Phase) := U i k-m i
    (∀ i, Integrable (U i) μ) ∧ Measurable (Function.uncurry R) ∧
    (∀ i,∫⁻ k,ENNReal.ofReal ‖R i k‖ ∂μ≤2*D) := by
  intro m R
  have hUi (i : Phase) : Measurable (U i) := by
    change Measurable (Function.uncurry U ∘ (fun k : Phase=>(i,k)))
    exact hUm.comp (measurable_const.prodMk measurable_id)
  have hI (i : Phase) : Integrable (U i) μ := by
    refine ⟨(hUi i).aestronglyMeasurable,?_⟩
    change (∫⁻ k, ‖U i k‖ₑ ∂μ)<⊤
    simpa only [← ofReal_norm] using (hU i).trans_lt (lt_top_iff_ne_top.mpr hD)
  have hm : Measurable m := hUm.stronglyMeasurable.integral_prod_right'.measurable
  have hmean (i : Phase) : ENNReal.ofReal ‖m i‖≤D := by
    refine (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal (hI i).norm (ae_of_all _ fun _=>norm_nonneg _)]
    exact hU i
  refine ⟨hI,hUm.sub (hm.comp measurable_fst),?_⟩
  intro i
  calc
    _ ≤ ∫⁻ k,ENNReal.ofReal ‖U i k‖+ENNReal.ofReal ‖m i‖ ∂μ := lintegral_mono fun k=>by
      rw [←ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (norm_sub_le _ _)
    _ = (∫⁻ k,ENNReal.ofReal ‖U i k‖ ∂μ)+ENNReal.ofReal ‖m i‖ := by
      rw [lintegral_add_left (hUi i).norm.ennreal_ofReal]
      simp
    _ ≤ 2*D := by rw [two_mul]; exact add_le_add (hU i) (hmean i)
end RieszChaos.ProofsB
