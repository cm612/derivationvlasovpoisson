module
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import RieszChaos.Setting.Measures
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set Filter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
/-- Regularity of a smooth bounded kernel averaged against a continuous
transport of a fixed finite law. No time derivative of the measure
is invoked, and uniform derivative bounds are for legitimacy only. -/
theorem mid_fixedlaw_reg {μ : Measure Phase} [IsFiniteMeasure μ]
    (Ψ : ℝ→Phase→Phase) (hΨ : Continuous (Function.uncurry Ψ))
    (K : Phase×Phase→Pos) (hK : ContDiff ℝ 1 K)
    {B D : ℝ} (hB : ∀ q,‖K q‖≤B) (hD : ∀ q,‖fderiv ℝ K q‖≤D) :
    let F (q : ℝ×Phase) := ∫ w,K (q.2,Ψ q.1 w) ∂μ
    Continuous F ∧
    (∀ r z,DifferentiableAt ℝ (fun v=>F (r,v)) z) ∧
    Continuous (fun q : ℝ×Phase=>fderiv ℝ (fun v=>F (q.1,v)) q.2) := by
  intro F
  let L : Phase→L[ℝ](Phase×Phase) := ContinuousLinearMap.inl ℝ Phase Phase
  let R (q : ℝ×Phase) (w : Phase) := K (q.2,Ψ q.1 w)
  let G (q : ℝ×Phase) (w : Phase) := (fderiv ℝ K (q.2,Ψ q.1 w)).comp L
  have hKd : Continuous (fderiv ℝ K) := hK.continuous_fderiv (by norm_num)
  have hm (q : ℝ×Phase) : Continuous (fun w : Phase=>(q.2,Ψ q.1 w)) :=
    continuous_const.prodMk (hΨ.comp (continuous_const.prodMk continuous_id))
  have hm' (w : Phase) : Continuous (fun q : ℝ×Phase=>(q.2,Ψ q.1 w)) :=
    continuous_snd.prodMk (hΨ.comp (continuous_fst.prodMk continuous_const))
  have hRm (q : ℝ×Phase) : Continuous (R q) := hK.continuous.comp (hm q)
  have hRmc (w : Phase) : Continuous (fun q=>R q w) := hK.continuous.comp (hm' w)
  have hGm (q : ℝ×Phase) : Continuous (G q) := (hKd.comp (hm q)).clm_comp continuous_const
  have hGmc (w : Phase) : Continuous (fun q=>G q w) := (hKd.comp (hm' w)).clm_comp continuous_const
  have hGbd (q : ℝ×Phase) (w : Phase) : ‖G q w‖≤D*‖L‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (hD _) (norm_nonneg _))
  have hF : Continuous F := by
    change Continuous (fun q=>∫ w,R q w ∂μ)
    exact continuous_of_dominated (bound:=fun _=>B) (fun q=>(hRm q).aestronglyMeasurable)
      (fun q=>ae_of_all _ fun w=>hB _) (integrable_const _) (ae_of_all _ hRmc)
  have hGc : Continuous (fun q=>∫ w,G q w ∂μ) :=
    continuous_of_dominated (bound:=fun _=>D*‖L‖) (fun q=>(hGm q).aestronglyMeasurable)
      (fun q=>ae_of_all _ (hGbd q)) (integrable_const _) (ae_of_all _ hGmc)
  have hfd (r : ℝ) (z w : Phase) : HasFDerivAt (fun v=>R (r,v) w) (G (r,z) w) z := by
    have hpair : HasFDerivAt (fun v : Phase=>(v,Ψ r w)) L z :=
      (hasFDerivAt_id z).prodMk (hasFDerivAt_const (Ψ r w) z)
    exact ((hK.differentiable one_ne_zero _).hasFDerivAt.comp z hpair)
  have hFder (r : ℝ) (z : Phase) : HasFDerivAt (fun v=>F (r,v)) (∫ w,G (r,z) w ∂μ) z := by
    change HasFDerivAt (fun v=>∫ w,R (r,v) w ∂μ) _ _
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F:=fun v w=>R (r,v) w) (F':=fun v w=>G (r,v) w) (s:=univ) (bound:=fun _=>D*‖L‖) (μ:=μ)
      univ_mem (Eventually.of_forall fun v=>(hRm (r,v)).aestronglyMeasurable) ?_
      (hGm (r,z)).aestronglyMeasurable (ae_of_all _ fun w v _=>hGbd (r,v) w)
      (integrable_const _) (ae_of_all _ fun w v _=>hfd r v w)
    exact (integrable_const B).mono' (hRm (r,z)).aestronglyMeasurable (ae_of_all _ fun w=>hB _)
  exact ⟨hF,fun r z=>(hFder r z).differentiableAt,hGc.congr (fun q=>(hFder q.1 q.2).fderiv.symm)⟩
end RieszChaos.ProofsB
