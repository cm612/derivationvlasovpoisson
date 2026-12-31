module
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import RieszChaos.Setting.Measures
public import RieszChaos.ProofsB.Cut.MovingParam
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set Filter
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 710000 in
/-- Regularity of a smooth bounded kernel averaged against a continuous
transport of a fixed finite law. No time derivative of the measure
is invoked, and uniform derivative bounds are for legitimacy only. -/
theorem cut_sym_param_fixedlaw {μ : Measure Phase} [IsProbabilityMeasure μ]
    (Ψ : ℝ→Phase→Phase) (hΨ : Continuous (Function.uncurry Ψ))
    (K : ℝ → Phase×Phase→ℝ) (hK : CutParam K)
    {B D : ℝ} (hB : ∀ t q,‖K t q‖≤B) (hD : ∀ t q,‖fderiv ℝ (K t) q‖≤D) :
    let F (t : ℝ) (z : Phase) := ∫ w,K t (z,Ψ t w) ∂μ
    CutParam F ∧ ∀ r z, ‖F r z‖ ≤ B ∧
      ‖fderiv ℝ (F r) z‖ ≤ D*‖ContinuousLinearMap.inl ℝ Phase Phase‖ := by
  intro F
  let L : Phase→L[ℝ](Phase×Phase) := ContinuousLinearMap.inl ℝ Phase Phase
  let R (q : ℝ×Phase) (w : Phase) := K q.1 (q.2,Ψ q.1 w)
  let G (q : ℝ×Phase) (w : Phase) := (fderiv ℝ (K q.1) (q.2,Ψ q.1 w)).comp L
  have hm (q : ℝ×Phase) : Continuous (fun w : Phase=>(q.1,q.2,Ψ q.1 w)) :=
    continuous_const.prodMk (continuous_const.prodMk (hΨ.comp (continuous_const.prodMk continuous_id)))
  have hm' (w : Phase) : Continuous (fun q : ℝ×Phase=>(q.1,q.2,Ψ q.1 w)) :=
    continuous_fst.prodMk (continuous_snd.prodMk (hΨ.comp (continuous_fst.prodMk continuous_const)))
  have hRm (q : ℝ×Phase) : Continuous (R q) := hK.cont.comp (hm q)
  have hRmc (w : Phase) : Continuous (fun q=>R q w) := hK.cont.comp (hm' w)
  have hGm (q : ℝ×Phase) : Continuous (G q) := (hK.der.comp (hm q)).clm_comp continuous_const
  have hGmc (w : Phase) : Continuous (fun q=>G q w) := (hK.der.comp (hm' w)).clm_comp continuous_const
  have hGbd (q : ℝ×Phase) (w : Phase) : ‖G q w‖≤D*‖L‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (hD _ _) (norm_nonneg _))
  have hF : Continuous (Function.uncurry F) := by
    change Continuous (fun q=>∫ w,R q w ∂μ)
    exact continuous_of_dominated (bound:=fun _=>B) (fun q=>(hRm q).aestronglyMeasurable)
      (fun q=>ae_of_all _ fun w=>hB _ _) (integrable_const _) (ae_of_all _ hRmc)
  have hGc : Continuous (fun q=>∫ w,G q w ∂μ) :=
    continuous_of_dominated (bound:=fun _=>D*‖L‖) (fun q=>(hGm q).aestronglyMeasurable)
      (fun q=>ae_of_all _ (hGbd q)) (integrable_const _) (ae_of_all _ hGmc)
  have hfd (r : ℝ) (z w : Phase) : HasFDerivAt (fun v=>R (r,v) w) (G (r,z) w) z := by
    have hpair : HasFDerivAt (fun v : Phase=>(v,Ψ r w)) L z :=
      (hasFDerivAt_id z).prodMk (hasFDerivAt_const (Ψ r w) z)
    exact ((hK.diff r _).hasFDerivAt.comp z hpair)
  have hFder (r : ℝ) (z : Phase) : HasFDerivAt (F r) (∫ w,G (r,z) w ∂μ) z := by
    change HasFDerivAt (fun v=>∫ w,R (r,v) w ∂μ) _ _
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F:=fun v w=>R (r,v) w) (F':=fun v w=>G (r,v) w) (s:=univ) (bound:=fun _=>D*‖L‖) (μ:=μ)
      univ_mem (Eventually.of_forall fun v=>(hRm (r,v)).aestronglyMeasurable) ?_
      (hGm (r,z)).aestronglyMeasurable (ae_of_all _ fun w v _=>hGbd (r,v) w)
      (integrable_const _) (ae_of_all _ fun w v _=>hfd r v w)
    exact (integrable_const B).mono' (hRm (r,z)).aestronglyMeasurable (ae_of_all _ fun w=>hB _ _)
  refine ⟨⟨hF,fun r z=>(hFder r z).differentiableAt,
    hGc.congr (fun q=>(hFder q.1 q.2).fderiv.symm)⟩,?_⟩
  intro r z
  refine ⟨(norm_integral_le_integral_norm _).trans ?_,?_⟩
  · simpa using integral_mono_of_nonneg (μ := μ) (ae_of_all _ fun w => norm_nonneg _)
      (integrable_const B) (ae_of_all _ fun w => hB r (z,Ψ r w))
  · rw [(hFder r z).fderiv]
    refine (norm_integral_le_integral_norm _).trans ?_
    simpa using integral_mono_of_nonneg (μ := μ) (ae_of_all _ fun w => norm_nonneg _)
      (integrable_const (D*‖L‖)) (ae_of_all _ (hGbd (r,z)))
end RieszChaos.ProofsB
