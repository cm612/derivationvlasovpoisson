module
public import ChaosF.Section5.Proofs.BackTransferScaled

@[expose] public section
namespace ChaosF.Proofs
open Set CoulombCutoff RepulsiveChaos ChaosF.S5

/-- A global Hessian bound yields a quadratic Taylor error, using the
segment mean-value theorem twice. -/
theorem back_taylor {G : Phase→Phase} (hG : ContDiff ℝ 2 G) {D : ℝ}
    (hD : 0≤D) (hD₂ : ∀ x,‖iteratedFDeriv ℝ 2 G x‖≤D) (x y : Phase) :
    ‖G y-G x-fderiv ℝ G x (y-x)‖≤D*‖y-x‖^2 := by
  have hfd := (hG.fderiv_right (m:=1) (by norm_num)).differentiable (by norm_num)
  have h2 (z : Phase) : ‖fderiv ℝ (fderiv ℝ G) z‖≤D := by
    rw [←norm_iteratedFDeriv_one (f:=fderiv ℝ G),norm_iteratedFDeriv_fderiv]
    exact hD₂ z
  have hdiff (z : Phase) :
      ‖fderiv ℝ G z-fderiv ℝ G x‖≤D*‖z-x‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (fun u _=>hfd u) (fun u _=>h2 u)
      (convex_univ : Convex ℝ (univ:Set Phase)) (mem_univ _) (mem_univ _)
  let S := Metric.closedBall x ‖y-x‖
  have hbound (z : Phase) (hz : z∈S) : ‖fderiv ℝ G z-fderiv ℝ G x‖≤D*‖y-x‖ :=
    (hdiff z).trans (mul_le_mul_of_nonneg_left (by simpa [S,Metric.mem_closedBall,dist_eq_norm] using hz) hD)
  have hz : x∈S := by simp [S]
  have hy : y∈S := by simp [S,Metric.mem_closedBall,dist_eq_norm]
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le' (φ:=fderiv ℝ G x)
    (fun z _=>hG.differentiable (by norm_num) z) hbound (convex_closedBall x _) hz hy
  exact h.trans_eq (by ring)

/-- The derivative of the scaled map is exactly the conjugated derivative
appearing in recvBack. This also supplies its measurability. -/
theorem back_recv_deriv_identity {N : ℕ} (I : Step N) (E : Env) (hh : I.h≠0)
    {G : Phase→Phase} (hG : ContDiff ℝ 2 G)
    (he : G=fun z=>backScaleL I.h⁻¹ (E.φ I.b I.a (backScaleL I.h z))) :
    ∀ z s, recvBack I E z s = -fderiv ℝ G (backScaleL I.h⁻¹ (E.φ I.a I.b z)) s := by
  let U := backScaleL I.h
  let V := backScaleL I.h⁻¹
  have hVi (x : Phase) : V (U x)=x := back_scale_inv hh x
  have hUi (x : Phase) : U (V x)=x := by
    change (I.h • (I.h⁻¹ • x.1),x.2)=x
    rw [smul_smul,mul_inv_cancel₀ hh,one_smul]
  have hφeq : E.φ I.b I.a = fun x=>U (G (V x)) := by
    funext x
    rw [he]
    change _=U (V (E.φ I.b I.a (U (V x))))
    rw [hUi,hUi]
  have hφd : Differentiable ℝ (E.φ I.b I.a) := by
    rw [hφeq]
    exact U.differentiable.comp ((hG.differentiable (by norm_num)).comp V.differentiable)
  intro z s
  let x := V (E.φ I.a I.b z)
  have hd : HasFDerivAt G (V.comp ((fderiv ℝ (E.φ I.b I.a) (U x)).comp U)) x := by
    rw [he]
    exact V.hasFDerivAt.comp x ((hφd (U x)).hasFDerivAt.comp x U.hasFDerivAt)
  rw [hd.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
  change -V (fderiv ℝ (E.φ I.b I.a) (E.φ I.a I.b z) (U s))=
    -V (fderiv ℝ (E.φ I.b I.a) (U x) (U s))
  rw [show U x=E.φ I.a I.b z from hUi _]

theorem back_recv_valid {N : ℕ} (I : Step N) (E : Env) {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (ha : I.a∈paddedWindow E.T pad) (hb : I.b∈paddedWindow E.T pad)
    (hh : I.h≠0) {G : Phase→Phase} (hG : ContDiff ℝ 2 G)
    (he : G=fun z=>backScaleL I.h⁻¹ (E.φ I.b I.a (backScaleL I.h z)))
    {B : ℝ} (hB : ∀ x,‖fderiv ℝ G x‖≤B) : IsRecv B (recvBack I E) := by
  have hident := back_recv_deriv_identity I E hh hG he
  have hφc : Continuous (E.φ I.a I.b) := continuousOn_univ.mp
    (hE.flow.joint_continuous.comp ((continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn)
      (fun z _=>⟨ha,hb,mem_univ _⟩))
  let D := fun z=>fderiv ℝ G (backScaleL I.h⁻¹ (E.φ I.a I.b z))
  have hDc : Continuous D := (hG.continuous_fderiv (by norm_num)).comp
    ((backScaleL I.h⁻¹).continuous.comp hφc)
  refine ⟨?_,?_,?_⟩
  · have hm : Continuous (fun q : Phase×Phase=> -(D q.1 (q.2))) :=
      ((hDc.comp continuous_fst).clm_apply continuous_snd).neg
    have heq : Function.uncurry (recvBack I E)=(fun q : Phase×Phase=> -(D q.1 (q.2))) :=
      funext fun q=>hident q.1 q.2
    rw [heq]
    exact hm.measurable
  · intro z
    have heq : recvBack I E z=(-(D z) : Phase→L[ℝ] Phase) := funext (hident z)
    rw [heq]
    exact ⟨fun x y=>map_add (-(D z)) x y,fun c x=>map_smul (-(D z)) c x⟩
  · intro z s
    rw [hident,norm_neg]
    exact ((D z).le_opNorm s).trans (mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _))

end ChaosF.Proofs
