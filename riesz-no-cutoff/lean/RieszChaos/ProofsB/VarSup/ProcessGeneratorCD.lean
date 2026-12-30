module

public import RieszChaos.ProofsB.VarSup.ProcessSingularConv
public import RieszChaos.ProofsB.GenAct
public import RieszChaos.Main.ProcessData

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace RieszChaos.ProofsB

/-- The fixed-frame generator maps bounded continuous tests to continuously
differentiable functions with uniformly bounded derivative. -/
theorem varSup_gen_cd {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (h1 : 1 < α) (hm : α ≤ maxSubcriticalAlpha)
    (D : LinearisedData α T f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ processTimeInterval T, ∀ (g : Phase → ℝ),
      Continuous g → ∀ A : ℝ, 0 ≤ A → (∀ z, |g z| ≤ A) →
        ContDiff ℝ 1 (genAct α f D.Φ s g) ∧
          ∀ z, ‖fderiv ℝ (genAct α f D.Φ s g) z‖ ≤ M * A := by
  have hα : IsRieszExponent α := isRieszExponent_of_le_maxSubcriticalAlpha h1 hm
  have h2 : α < 2 := by rw [maxSubcriticalAlpha_eq] at hm; linarith
  obtain ⟨C, hC, hconv⟩ := varSup_singular_conv hf h1 h2
  obtain ⟨F, hF, hflow⟩ := Proofs.rk_flow_fderiv_bound hf D.frame
  obtain ⟨B, hB, hscore⟩ := hf.score_boundedLipschitz.bounded
  obtain ⟨_, _, hrow⟩ := varSup_aux_row hf hα
  obtain ⟨E, hE, hfield⟩ := hf.field_boundedLipschitz.bounded
  refine ⟨C * B * F, by positivity, ?_⟩
  intro s hs g hg A hA hb
  have hs' := mem_profileTimeInterval_of_mem_processTimeInterval hs
  let μ := vlasovMeasure f s
  let _ : IsProbabilityMeasure μ := hf.isProbabilityMeasure_vlasovMeasure D.frame hs'
  let W (y : Phase) : Pos →L[ℝ] ℝ := g (D.Φ 0 s y) • innerSL ℝ (velocityScore f s y)
  have hback : Continuous (fun y : Phase => D.Φ 0 s y) :=
    D.frame.characteristics.contDiffOn_backward.continuousOn.comp_continuous
      (continuous_const.prodMk continuous_id) (fun y => ⟨hs', mem_univ y⟩)
  have hsc : Continuous (velocityScore f s) :=
    (Proofs.pr_score_continuousOn hf.toC2).comp_continuous
      (continuous_const.prodMk continuous_id) (fun y => ⟨hs', mem_univ y⟩)
  have hmW : Measurable W :=
    ((hg.comp hback).smul ((innerSL ℝ (E := Pos)).continuous.comp hsc)).measurable
  have hW (y : Phase) : ‖W y‖ ≤ A * B := by
    rw [show W y = g (D.Φ 0 s y) • innerSL ℝ (velocityScore f s y) from rfl,
      norm_smul, innerSL_apply_norm, Real.norm_eq_abs]
    exact mul_le_mul (hb _) (hscore s hs' y) (norm_nonneg _) hA
  let R := varSupConv μ W (rieszKernel α)
  obtain ⟨hR, hRd⟩ := hconv s hs' W hmW (A * B) (mul_nonneg hA hB) hW
  let P (z : Phase) := position (D.Φ s 0 z)
  have hP : ContDiff ℝ 1 P := (Proofs.rk_flow_contDiff D.frame hs').fst
  have hPd (z : Phase) : ‖fderiv ℝ P z‖ ≤ F := by
    have h := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp z
      (((Proofs.rk_flow_contDiff D.frame hs').differentiable (by norm_num)) z).hasFDerivAt
    have he : fderiv ℝ P z = (ContinuousLinearMap.fst ℝ Pos Pos).comp
        (fderiv ℝ (fun w : Phase => D.Φ s 0 w) z) := h.fderiv
    rw [he]
    exact ((ContinuousLinearMap.fst ℝ Pos Pos).opNorm_comp_le _).trans
      (((mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_fst_le ℝ Pos Pos)
        (norm_nonneg _)).trans_eq (one_mul _)).trans (hflow s hs' z))
  let e := ∫ y, W y (rieszField α f s (position y)) ∂μ
  have hEval : Continuous (fun p : (Pos →L[ℝ] ℝ) × Pos => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hEint : Integrable (fun y => W y (rieszField α f s (position y))) μ := by
    have hme : Measurable (fun y : Phase => rieszField α f s (position y)) :=
      (Proofs.pr_field_measurable hf.toC2 hs').comp measurable_fst
    refine (integrable_const (A * B * E)).mono'
      (hEval.measurable.comp (hmW.prodMk hme)).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    exact ((W y).le_opNorm _).trans
      (mul_le_mul (hW y) (hfield s hs' y) (norm_nonneg _) (mul_nonneg hA hB))
  have hRint (x : Pos) : Integrable (fun y => W y (rieszKernel α (y.1 - x))) μ := by
    have hmk : Measurable (fun y : Phase => rieszKernel α (y.1 - x)) :=
      (Proofs.pr_rieszKernel_measurable α).comp (measurable_fst.sub_const x)
    refine ((hrow s hs' x).1.const_mul (A * B)).mono'
      (hEval.measurable.comp (hmW.prodMk hmk)).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    exact ((W y).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hW y) (norm_nonneg _))
  have heq : genAct α f D.Φ s g = fun z => R (P z) - e := by
    funext z
    unfold genAct physAct R varSupConv e
    rw [← integral_sub (hRint (P z)) hEint]
    apply integral_congr_ae
    refine ae_of_all _ fun y => ?_
    change inner ℝ (velocityScore f s y)
        (rieszKernel α (y.1 - P z) - rieszField α f s y.1) * g (D.Φ 0 s y) =
      W y (rieszKernel α (y.1 - P z)) - W y (rieszField α f s y.1)
    have hWa (v : Pos) : W y v = g (D.Φ 0 s y) * inner ℝ (velocityScore f s y) v := rfl
    rw [hWa, hWa, inner_sub_right]
    ring
  change ContDiff ℝ 1 R at hR
  rw [heq]
  refine ⟨(hR.comp hP).sub contDiff_const, ?_⟩
  intro z
  have hd := (((hR.differentiable (by norm_num)) (P z)).hasFDerivAt.comp z
    ((hP.differentiable (by norm_num)) z).hasFDerivAt).sub_const e
  have hdf := hd.fderiv
  dsimp only [Function.comp_def] at hdf
  rw [hdf]
  calc
    _ ≤ ‖fderiv ℝ R (P z)‖ * ‖fderiv ℝ P z‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (C * (A * B)) * F :=
      mul_le_mul (hRd (P z)) (hPd z) (norm_nonneg _) (mul_nonneg hC (mul_nonneg hA hB))
    _ = (C * B * F) * A := by ring

end RieszChaos.ProofsB
