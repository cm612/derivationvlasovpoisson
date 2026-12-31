module
public import RieszChaos.ProofsB.Cut.OuterMixTriple

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory

theorem cut_outer_grad_meas_of_cont (p : ℝ → Phase → Phase → ℝ)
    (hc : Continuous (fun t : ℝ × Phase × Phase => p t.1 t.2.1 t.2.2)) (s : ℝ) :
    Measurable (fun q : Phase × Phase => (fderiv ℝ (fun y => p s y q.2) q.1).comp
      (ContinuousLinearMap.inr ℝ Pos Pos)) := by
  let F (w y : Phase) := p s y w
  have hf : Continuous (Function.uncurry F) :=
    hc.comp (continuous_const.prodMk (continuous_snd.prodMk continuous_fst) :
      Continuous (fun t : Phase × Phase => (s,t.2,t.1)))
  have hm' := (measurable_fderiv_with_param ℝ hf).comp
    (measurable_swap : Measurable (Prod.swap : Phase × Phase → Phase × Phase))
  have he : Continuous (fun L : Phase →L[ℝ] ℝ => L.comp (ContinuousLinearMap.inr ℝ Pos Pos)) :=
    continuous_id.clm_comp continuous_const
  exact he.measurable.comp hm'

theorem cut_outer_soft_g_meas (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N))
    {N : ℕ} (hN : 1 ≤ N) {a r : ℝ} (hA : 0 < a) (hAR : a ≤ r) (h s : ℝ) :
    Measurable (Function.uncurry (cut_outer_soft_g D N a r h s)) := by
  have hq := cut_outer_mix_soft_kernel_param D hm ha hN hA hAR
  have hc := (cut_outer_mix_soft_primitive_smooth D (h:=h) (cut_path_flow_all D) hq).continuous
  exact cut_outer_grad_meas_of_cont (micTriKernel D.T h (bKernel (cut_outer_soft_pair D N a r)) D.flow.Φ) hc s

end RieszChaos.ProofsB
