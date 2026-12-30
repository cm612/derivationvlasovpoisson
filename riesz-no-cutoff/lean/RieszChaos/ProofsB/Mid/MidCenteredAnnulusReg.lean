module
public import RieszChaos.ProofsB.Mid.MidAnnulusMeanReg
public import RieszChaos.ProofsB.MshC1
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
/-- The physical centered annular force has all the regularity
needed by M4's time-integral theorem. The same applies to any
fixed continuous linear functional of that force. -/
theorem mid_centered_annulus_reg {α T c B ν : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : 1<α) (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) (hc : 0<c) (hcB : c≤B) (hν : 0<ν) :
    let β := midAnnulusClamped α T χ c B ν f
    Continuous (fun q : ℝ×Phase×Phase=>β q.1 q.2.1 q.2.2) ∧
    (∀ r w,DifferentiableAt ℝ (fun q : Phase×Phase=>β r q.1 q.2) w) ∧
    Continuous (fun q : ℝ×Phase×Phase=>fderiv ℝ (fun w : Phase×Phase=>β q.1 w.1 w.2) q.2) := by
  intro β
  let F (q : ℝ×Phase) := midAnnulusMean α χ c B ν f (micClamp T q.1) q.2
  let K (q : Phase×Phase) := midAnnulusRaw α χ c B ν q.1 q.2
  have hK : ContDiff ℝ 1 K := mid_annulus_raw_reg hα hχ hc hcB hν
  obtain ⟨hFc,hFd,hFgc⟩ := mid_annulus_mean_reg hα hb hframe hχ hc hcB hν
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
