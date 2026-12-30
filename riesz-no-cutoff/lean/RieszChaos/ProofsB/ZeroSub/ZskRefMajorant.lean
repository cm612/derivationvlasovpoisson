module

public import RieszChaos.ProofsB.ZeroSub.ZstMixture
public import RieszChaos.ProofsB.FlatOperatorBounds

/-! # A cutoff-independent force majorant for the flat reference profile -/

@[expose] public section

open MeasureTheory Filter RieszChaos.Proofs
open scoped InnerProductSpace

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}

/-- The cutoff does not increase the pointwise magnitude of the force. -/
private theorem zsk_cut_norm_le (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    (u : Pos) : ‖regularisedKernel α χ R u‖ ≤ ‖rieszKernel α u‖ := by
  have hr := div_nonneg (norm_nonneg u) hR.le
  rw [regularisedKernel_of_pos hR, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (hχ.le_one hr))]
  exact (mul_le_mul_of_nonneg_right (sub_le_self _ (hχ.nonneg hr))
    (norm_nonneg _)).trans_eq (one_mul _)

/-- Bound the regularised centre by the unregularised absolute row integral. -/
theorem zsk_ref_field_bound (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    (hχ : SmoothCutoff χ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ R : ℝ, 0 < R → ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ‖regularisedRieszField α χ R f t x‖ ≤ M := by
  obtain ⟨M, hM, hrow⟩ := zst_kernel_col_uniform hf.schwartz hα
  refine ⟨M, hM, fun R hR t ht x => ?_⟩
  have hrow' : Integrable (fun y : Phase => ‖rieszKernel α (x-y.1)‖)
        (vlasovMeasure f t) ∧
      (∫ y : Phase, ‖rieszKernel α (x-y.1)‖ ∂vlasovMeasure f t) ≤ M := by
    simp_rw [be_K_norm_comm α x]
    exact hrow t ht x
  have hi : Integrable (fun y : Phase => regularisedKernel α χ R (x-y.1))
      (vlasovMeasure f t) :=
    hrow'.1.mono' ((pr_regKernel_measurable hχ hR).comp
      (measurable_const.sub measurable_fst)).aestronglyMeasurable
      (Eventually.of_forall fun y => zsk_cut_norm_le hχ hR (x-y.1))
  have heq : (∫ y : Phase, regularisedKernel α χ R (x-y.1) ∂vlasovMeasure f t) =
      regularisedRieszField α χ R f t x := by
    rw [FlatM4.flat_vlasov_integral hf ht]
    have hi' := (FlatM4.flat_vlasov_integrable hf ht _).1 hi
    rw [Measure.volume_eq_prod, integral_prod _ (by rw [← Measure.volume_eq_prod]; exact hi')]
    unfold regularisedRieszField
    congr 1
    funext y
    change (∫ v : Pos, f t (y,v) • regularisedKernel α χ R (x-y)) = _
    rw [spatialDensity, integral_smul_const]
  rw [← heq]
  exact (norm_integral_le_integral_norm _).trans <|
    (integral_mono hi.norm hrow'.1 (fun y => zsk_cut_norm_le hχ hR (x-y.1))).trans hrow'.2

/-- The reference kernel is controlled by the flat score weight and the
uncut absolute Riesz force. -/
theorem zsk_ref_reg_majorant (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    (hχ : SmoothCutoff χ) :
    ∃ B E : ℝ, 0 ≤ B ∧ 0 ≤ E ∧ ∀ R : ℝ, 0 < R → ∀ t ∈ profileTimeInterval T,
      ∀ x y : Phase,
      ‖regularisedLinearisedKernel α χ R f t x y‖ ≤
        B * FlatM4.flatWeight f t x * (‖rieszKernel α (x.1-y.1)‖ + E) := by
  obtain ⟨frame⟩ := FlatM4.exists_vlasovFrame_rich hf hα
  obtain ⟨B, hB, hs⟩ := FlatM4.flat_score_bound hf hα frame
  obtain ⟨E, hE, he⟩ := zsk_ref_field_bound hα hf hχ
  refine ⟨B, E, hB, hE, fun R hR t ht x y => ?_⟩
  have hs' : ‖velocityScore f t x‖ ≤ B * FlatM4.flatWeight f t x := by
    by_cases hx : f t x = 0
    · simpa [velocityScore_of_zero f t x hx, FlatM4.flatWeight, hx] using hB
    · simpa [FlatM4.flatWeight, hx] using hs t ht x
  have hF : ‖regularisedForceKernel α χ R f t x y‖ ≤ ‖rieszKernel α (x.1-y.1)‖ + E :=
    (norm_sub_le _ _).trans (add_le_add (zsk_cut_norm_le hχ hR _) (he R hR t ht x.1))
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul hs' hF (norm_nonneg _)
      (mul_nonneg hB (FlatM4.flatWeight_pos f t x (hf.nonnegative t ht x)).le))

#print axioms zsk_ref_field_bound
#print axioms zsk_ref_reg_majorant

end RieszChaos.ProofsB
