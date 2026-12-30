module

public import RieszChaos.ProofsB.ZeroSub.ZstReferenceContinuity
public import RieszChaos.ProofsB.FlatFarContinuity
public import RieszChaos.ProofsB.ZeroSub.ZsbRegBound
public import RieszChaos.ProofsB.ZeroSub.ZscReferenceCentre

/-! # The flat reference generator at a fixed positive regularisation radius -/

@[expose] public section

open MeasureTheory Set Filter RieszChaos.Proofs RieszChaos.FlatM4
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB

private theorem zst_reg_field_cont {α T R : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    (hχ : SmoothCutoff χ) (hR : 0 < R) :
    ContinuousOn (fun p : ℝ × Pos => regularisedRieszField α χ R f p.1 p.2)
      (profileTimeInterval T ×ˢ (univ : Set Pos)) := by
  obtain ⟨W, _, _, hWi, hWb, _⟩ := FlatM4.exists_spatialMajorant hf
  have hKc := pr_regKernel_continuous hα hχ hR
  have hKb := pr_regKernel_bound hα hχ hR
  have hρc := FlatM4.spatialDensity_continuousOn hf
  unfold regularisedRieszField
  refine continuousOn_of_dominated (bound := fun y => W y * R ^ (-α)) ?_ ?_ (hWi.mul_const _) ?_
  · intro p hp
    have hρ : Continuous (spatialDensity f p.1) := by
      apply continuousOn_univ.mp
      exact hρc.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun y hy => ⟨hp.1, hy⟩)
    exact (hρ.smul (hKc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · intro p hp
    refine Eventually.of_forall fun y => ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hWb p.1 hp.1 y) (hKb _) (norm_nonneg _)
      ((abs_nonneg _).trans (hWb p.1 hp.1 y))
  · refine Eventually.of_forall fun y => ?_
    have hρ : ContinuousOn (fun p : ℝ × Pos => spatialDensity f p.1 y)
        (profileTimeInterval T ×ˢ (univ : Set Pos)) :=
      hρc.comp (continuous_fst.prodMk continuous_const).continuousOn
        (fun p hp => ⟨hp.1, mem_univ _⟩)
    exact hρ.smul (hKc.comp (continuous_snd.sub continuous_const)).continuousOn

private theorem zst_reg_field_bdd {α T R : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    (hχ : SmoothCutoff χ) (hR : 0 < R) {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovFrame α T f Φ) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) (x : Pos) :
    ‖regularisedRieszField α χ R f t x‖ ≤ R ^ (-α) := by
  have hb := pr_regKernel_bound hα hχ hR
  have hi := fc_spatialDensity_integrable hf ht
  have hd := fc_spatialDensity_nonneg hf ht
  unfold regularisedRieszField
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ y : Pos, spatialDensity f t y * R ^ (-α) := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        (hi.mul_const _)
      exact ae_of_all _ fun y => by
        change ‖spatialDensity f t y • regularisedKernel α χ R (x-y)‖ ≤ _
        rw [norm_smul, Real.norm_of_nonneg (hd y)]
        exact mul_le_mul_of_nonneg_left (hb _) (hd y)
    _ = _ := by rw [integral_mul_const, fc_spatialDensity_integral hf hΦ ht, one_mul]

theorem zst_reference_generator {α T R : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hf : FlatProfile α T f) (D : LinearisedData α T f)
    (hχ : SmoothCutoff χ) (hR : 0 < R) :
    ∃ L : ℝ → Lp ℝ 2 ((vlasovMeasure f 0).prod (vlasovMeasure f 0)),
      ContinuousOn L (profileTimeInterval T) ∧ ∀ t ∈ profileTimeInterval T,
        IsHilbertSchmidtKernel (vlasovMeasure f 0) (regularisedPulledBackKernel α χ R f D.Φ t) ∧
        RepresentsIntegralOperator (regularisedPulledBackKernel α χ R f D.Φ t)
          (zstKernelOperator (L t)) := by
  classical
  let μ := vlasovMeasure f 0
  let I := profileTimeInterval T
  haveI : IsProbabilityMeasure μ := hf.isProbabilityMeasure_vlasovMeasure_zero
  let K := regularisedPulledBackKernel α χ R f D.Φ
  obtain ⟨F⟩ := exists_vlasovFrame_rich hf hα
  have heq (t : ℝ) (ht : t ∈ I) : D.Φ t 0 = F.Φ t 0 :=
    zsb_forward_eq hα hf D.frame.characteristics F.frame.characteristics t ht
  have hm (t : ℝ) (ht : t ∈ I) : Measurable (Function.uncurry (K t)) :=
    zsb_reg_measurable hχ hR (hf.schwartz.contDiff _ ht).continuous
      (m2_flat_score_measurable hf ht) (D.frame.pushes_measure t ht).measurable
  have hc (p : Phase × Phase) : ContinuousOn (fun t => Function.uncurry (K t) p) I := by
    have hψ := flat_score_along_flow_continuousOn hf hα F p.1
    have hx := continuous_fst.comp_continuousOn (pr_flow_time_continuousOn F.frame p.1)
    have hy := continuous_fst.comp_continuousOn (pr_flow_time_continuousOn F.frame p.2)
    have hK := (pr_regKernel_continuous hα hχ hR).comp_continuousOn (hx.sub hy)
    have hE := (zst_reg_field_cont hα hf hχ hR).comp (continuousOn_id.prodMk hx)
      fun t ht => ⟨ht, mem_univ _⟩
    refine (hψ.inner (hK.sub hE)).congr ?_
    intro t ht
    unfold K Function.uncurry regularisedPulledBackKernel regularisedLinearisedKernel
      regularisedForceKernel position
    dsimp only
    rw [heq t ht]
    simp only [Function.comp_apply, Pi.sub_apply, id_eq]
  obtain ⟨C, hC, hscore⟩ := flat_score_flow_weight_bound hf hα F
  let W := flatWeight f 0
  have hWm : Measurable W := flatWeight_measurable 0
    (hf.schwartz.contDiff 0 (pr_zero_mem_interval hf)).continuous
  obtain ⟨Cw, _, hWs⟩ := flat_weight_sq_mu_bound hf
  have hW : MemLp W 2 μ := (memLp_two_iff_integrable_sq hWm.aestronglyMeasurable).mpr <|
    ⟨(hWm.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => sq_nonneg (W x))).mpr
        (hWs.trans_lt ENNReal.ofReal_lt_top)⟩
  let B (p : Phase × Phase) := (C * (R^(-α) + R^(-α))) * W p.1
  have hB : MemLp B 2 (μ.prod μ) :=
    (hW.comp_measurePreserving (measurePreserving_fst (μ := μ) (ν := μ))).const_mul _
  have hb (t : ℝ) (ht : t ∈ I) (p : Phase × Phase) : ‖Function.uncurry (K t) p‖ ≤ B p := by
    unfold Function.uncurry K regularisedPulledBackKernel regularisedLinearisedKernel
      regularisedForceKernel B position
    rw [heq t ht]
    refine (norm_inner_le_norm _ _).trans ?_
    have hs := hscore t ht p.1
    have hk := (norm_sub_le _ _).trans (add_le_add
      (pr_regKernel_bound hα hχ hR ((F.Φ t 0 p.1).1 - (F.Φ t 0 p.2).1))
      (zst_reg_field_bdd hα hf hχ hR F.frame ht (F.Φ t 0 p.1).1))
    exact (mul_le_mul hs hk (norm_nonneg _) ((norm_nonneg _).trans hs)).trans_eq (by ring)
  have hK (t : ℝ) (ht : t ∈ I) : IsHilbertSchmidtKernel μ (K t) :=
    hB.mono (hm t ht).aestronglyMeasurable (ae_of_all _ fun p =>
      (hb t ht p).trans (Real.le_norm_self _))
  let L (t : ℝ) : Lp ℝ 2 (μ.prod μ) := if ht : t ∈ I then (hK t ht).toLp _ else 0
  refine ⟨L, zst_lp_continuousOn_dom ?_ (fun t ht => (hm t ht).aestronglyMeasurable) hc hB hb, ?_⟩
  · intro t ht
    change t ∈ I at ht
    simp only [L, ht, dite_true]
    exact (hK t ht).coeFn_toLp
  · intro t ht
    change t ∈ I at ht
    refine ⟨hK t ht, ?_⟩
    simp only [L, ht, dite_true]
    exact zst_kernel_operator_rep (hK t ht)

#print axioms zst_reg_field_cont
#print axioms zst_reg_field_bdd
#print axioms zst_reference_generator

end RieszChaos.ProofsB
