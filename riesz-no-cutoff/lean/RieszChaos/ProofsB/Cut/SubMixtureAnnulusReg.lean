module

public import RieszChaos.ProofsB.Cut.SubMixtureAnnulus

@[expose] public section
namespace RieszChaos.ProofsB

open Set

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 350000 in
theorem cut_sub_mix_centered_annulus_reg (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {N : ℕ} (hN : 1 ≤ N)
    {c B ν : ℝ} (hc : 0<c) (hcB : c≤B) (hν : 0<ν) :
    let β := midAnnulusClamped D.α D.T D.χ c B ν (D.F N)
    Continuous (fun q : ℝ×Phase×Phase=>β q.1 q.2.1 q.2.2) ∧
    (∀ r w,DifferentiableAt ℝ (fun q : Phase×Phase=>β r q.1 q.2) w) ∧
    Continuous (fun q : ℝ×Phase×Phase=>fderiv ℝ (fun w : Phase×Phase=>β q.1 w.1 w.2) q.2) := by
  intro β
  let F (q : ℝ×Phase) := midAnnulusMean D.α D.χ c B ν (D.F N) (micClamp D.T q.1) q.2
  let K (q : Phase×Phase) := midAnnulusRaw D.α D.χ c B ν q.1 q.2
  have hK : ContDiff ℝ 1 K := mid_annulus_raw_reg D.hα.1 D.hχ hc hcB hν
  obtain ⟨hFc,hFd,hFgc⟩ := cut_sub_mix_annulus_mean_reg D hm hN hc hcB hν
  have hβc : Continuous (fun q : ℝ×Phase×Phase=>β q.1 q.2.1 q.2.2) := by
    change Continuous (fun q : ℝ×Phase×Phase=>K q.2-F (q.1,q.2.1))
    exact (hK.continuous.comp continuous_snd).sub (hFc.comp (continuous_fst.prodMk continuous_snd.fst))
  let D (q : ℝ×Phase×Phase) := fderiv ℝ K q.2-
    (fderiv ℝ (fun v=>F (q.1,v)) q.2.1).comp (ContinuousLinearMap.fst ℝ Phase Phase)
  have hDc : Continuous D :=
    ((hK.continuous_fderiv (by norm_num)).comp continuous_snd).sub
      ((hFgc.comp (continuous_fst.prodMk continuous_snd.fst)).clm_comp continuous_const)
  have hβd (r : ℝ) (w : Phase×Phase) : HasFDerivAt (fun q : Phase×Phase=>β r q.1 q.2) (D (r,w)) w := by
    have hF := (hFd r w.1).hasFDerivAt.comp w (ContinuousLinearMap.fst ℝ Phase Phase).hasFDerivAt
    exact (hK.differentiable one_ne_zero w).hasFDerivAt.sub hF
  exact ⟨hβc,fun r w=>(hβd r w).differentiableAt,hDc.congr (fun q=>(hβd q.1 q.2).fderiv.symm)⟩

end RieszChaos.ProofsB
