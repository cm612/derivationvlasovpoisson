module
public import RieszChaos.ProofsB.Cut.SymRegIntegral
public import RieszChaos.ProofsB.Cut.MovingRaw
@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 750000 in
theorem cut_sym_centered_fixedlaw {μ : Measure Phase} [IsProbabilityMeasure μ]
    (Ψ : ℝ → Phase → Phase) (hΨ : Continuous (Function.uncurry Ψ))
    (S : ℝ → Phase×Phase → ℝ) (hS : CutParam S)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (HB : ∀ t q, ‖S t q‖ ≤ B ∧ ‖fderiv ℝ (S t) q‖ ≤ C) :
    let M (t : ℝ) (z : Phase) := ∫ w,S t (z,Ψ t w) ∂μ
    let J (t : ℝ) := ∫ w, M t (Ψ t w) ∂μ
    let Q (t : ℝ) (q : Phase×Phase) := S t q-M t q.1-M t q.2+J t
    CutParam Q ∧ ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ t q,
      ‖Q t q‖ ≤ B ∧ ‖fderiv ℝ (Q t) q‖ ≤ C := by
  intro M J Q
  let : ContinuousSMul ℝ Pos := inferInstance
  let : ContinuousSMul ℝ Phase := Prod.continuousSMul
  let : ContinuousSMul ℝ (Phase × Phase) := Prod.continuousSMul
  obtain ⟨hM,HM⟩ := cut_sym_param_fixedlaw (μ:=μ) Ψ hΨ S hS
    (fun t q => (HB t q).1) (fun t q => (HB t q).2)
  have hM' : CutParam M := hM
  have hJ : Continuous J := by
    have hm (t : ℝ) : Continuous (fun w : Phase => M t (Ψ t w)) := by
      have hp : Continuous (fun w : Phase => (t,w)) := continuous_const.prodMk continuous_id
      exact hM'.cont.comp (continuous_const.prodMk (hΨ.comp hp))
    have ht (w : Phase) : Continuous (fun t : ℝ => M t (Ψ t w)) := by
      have hp : Continuous (fun t : ℝ => (t,w)) := continuous_id.prodMk continuous_const
      exact hM'.cont.comp (continuous_id.prodMk (hΨ.comp hp))
    exact continuous_of_dominated (bound:=fun _=>B) (fun t=>(hm t).aestronglyMeasurable)
      (fun t => ae_of_all _ (fun w => (HM t (Ψ t w)).1)) (integrable_const _) (ae_of_all _ ht)
  have hJp : CutParam (fun t (_ : Phase×Phase) => J t) := by
    refine ⟨hJ.comp continuous_fst,fun _ => differentiable_const _,?_⟩
    have he (p : ℝ×Phase×Phase) : fderiv ℝ (fun _ : Phase×Phase => J p.1) p.2 = 0 :=
      (hasFDerivAt_const (J p.1) p.2).fderiv
    simp_rw [he]
    exact continuous_const
  have h₁ : CutParam (fun (_ : ℝ) (q : Phase×Phase) => q.1) :=
    cut_param_smooth contDiff_snd.fst
  have h₂ : CutParam (fun (_ : ℝ) (q : Phase×Phase) => q.2) :=
    cut_param_smooth contDiff_snd.snd
  have HP : CutParam (fun t q => S t q-M t q.1-M t q.2+J t) :=
    cut_param_map₂ (cut_param_sub (cut_param_sub hS (cut_param_comp h₁ hM'))
      (cut_param_comp h₂ hM')) hJp (fun q : ℝ×ℝ=>q.1+q.2) (contDiff_fst.add contDiff_snd)
  let L₁ := ContinuousLinearMap.fst ℝ Phase Phase
  let L₂ := ContinuousLinearMap.snd ℝ Phase Phase
  let L := ContinuousLinearMap.inl ℝ Phase Phase
  have hJb (t : ℝ) : ‖J t‖ ≤ B := by
    refine (norm_integral_le_integral_norm _).trans ?_
    simpa using integral_mono_of_nonneg (μ:=μ) (ae_of_all _ fun _ => norm_nonneg _)
      (integrable_const B) (ae_of_all _ fun w => (HM t (Ψ t w)).1)
  refine ⟨HP,4*B,C+(C*‖L‖)*‖L₁‖+(C*‖L‖)*‖L₂‖,by positivity,by positivity,?_⟩
  intro t q
  constructor
  · exact (norm_add_le _ _).trans (by
      have H₁ := norm_sub_le (S t q-M t q.1) (M t q.2)
      have H₂ := norm_sub_le (S t q) (M t q.1)
      linarith [hJb t,(HB t q).1,(HM t q.1).1,(HM t q.2).1])
  · have h₁d : HasFDerivAt (fun q : Phase×Phase => M t q.1)
        ((fderiv ℝ (M t) q.1).comp L₁) q :=
      (hM'.diff t q.1).hasFDerivAt.comp q L₁.hasFDerivAt
    have h₂d : HasFDerivAt (fun q : Phase×Phase => M t q.2)
        ((fderiv ℝ (M t) q.2).comp L₂) q :=
      (hM'.diff t q.2).hasFDerivAt.comp q L₂.hasFDerivAt
    have he := ((((hS.diff t q).hasFDerivAt.sub h₁d).sub h₂d).add_const (J t)).fderiv
    change fderiv ℝ (Q t) q = _ at he
    rw [he]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (HB t q).2 ?_)) ?_)
    · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (HM t q.1).2 (norm_nonneg _))
    · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (HM t q.2).2 (norm_nonneg _))

end RieszChaos.ProofsB
