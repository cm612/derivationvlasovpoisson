module

public import RieszChaos.ProofsB.InfoData.PerturbScore
public import RieszChaos.ProofsB.Dense.ShortScoreModulus

/-! # The exact inverse-flow first jet has a uniform physical-time modulus -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set
open scoped NNReal

theorem dense_uniform_backward_first_jet {f : ℝ→Phase→ℝ} {φ : ℝ→ℝ→Phase→Phase}
    (hφ : CoulombCutoff.IsVlasovCharacteristic 1 f φ)
    {K : ℝ} (hK : 0 ≤ K)
    (hGc : Continuous (fun p : ℝ×Pos=>CoulombCutoff.selfField 1 f p.1 p.2))
    (hGd : ∀ t,Differentiable ℝ (CoulombCutoff.selfField 1 f t))
    (hDG : Continuous (fun p : ℝ×Pos=>fderiv ℝ (CoulombCutoff.selfField 1 f p.1) p.2))
    (hDE : ∀ t x,‖fderiv ℝ (rieszField 2 f t) x‖ ≤ K) :
    ∀ t : ℝ,0 ≤ t → ∀ z,
      ‖fderiv ℝ (φ 0 t) z-ContinuousLinearMap.id ℝ Phase‖ ≤ (1+K)*t*Real.exp ((1+K)*t) := by
  let G := CoulombCutoff.selfField 1 f
  let F := CoulombCutoff.vlasovField G
  let Dmax : NNReal := ⟨1+K,by positivity⟩
  have hF : CoulombCutoff.IsTimeDepFlow F φ := (CoulombCutoff.isVlasovCharacteristic_iff 1 f φ).mp hφ
  have hFc : Continuous (Function.uncurry F) := by
    have hg := hGc.comp (show Continuous (fun p : ℝ×Phase=>(p.1,p.2.1)) by fun_prop)
    unfold F CoulombCutoff.vlasovField Function.uncurry G
    exact continuous_snd.snd.prodMk hg
  have hFd (t : ℝ) : Differentiable ℝ (F t) := fun z=>
    (CoulombCutoff.hasFDerivAt_vlasovField ((hGd t) z.1).hasFDerivAt).differentiableAt
  have hDF : Continuous (fun p : ℝ×Phase=>fderiv ℝ (F p.1) p.2) := by
    have he : (fun p : ℝ×Phase=>fderiv ℝ (F p.1) p.2)=
      fun p=>CoulombCutoff.vlasovLinConst+CoulombCutoff.vlasovLinPart (fderiv ℝ (G p.1) p.2.1) :=
      funext fun p=>by unfold F; rw [CoulombCutoff.fderiv_vlasovField_eq (hGd p.1)]
    rw [he]
    have hg := hDG.comp (show Continuous (fun p : ℝ×Phase=>(p.1,p.2.1)) by fun_prop)
    exact continuous_const.add (CoulombCutoff.vlasovLinPart.continuous.comp hg)
  have hFdmax (r : ℝ) (w : Phase) : ‖fderiv ℝ (F r) w‖ ≤ Dmax := by
    refine (CoulombCutoff.norm_fderiv_vlasovField_le (hGd r) w).trans ?_
    have H := hDE r w.1
    rw [w1_riesz_coulomb_field] at H
    change _ ≤ 1+K
    linarith
  exact fun t ht z=>CoulombCutoff.w1_inverse_flow_jet_close hFc hFd hDF hFdmax hF t ht z

end RieszChaos.ProofsB
