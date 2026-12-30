module

public import RieszChaos.ProofsB.Cut.MovingJets
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter
open scoped InnerProductSpace

theorem cut_param_inverse {f : ℝ → Phase → ℝ} (hf : CutParam f) (hp : ∀ t z, 0 < f t z) :
    CutParam (fun t z => (f t z)⁻¹) := by
  have hd (t z) : HasFDerivAt (fun y => (f t y)⁻¹)
      ((-((f t z)^2)⁻¹) • fderiv ℝ (f t) z) z :=
    (hasDerivAt_inv (hp t z).ne').comp_hasFDerivAt z (hf.diff t z).hasFDerivAt
  refine ⟨hf.cont.inv₀ (fun p => (hp _ _).ne'),fun t z => (hd t z).differentiableAt,?_⟩
  simp_rw [(hd _ _).fderiv]
  exact (((hf.cont.pow 2).inv₀ (fun p => pow_ne_zero 2 (hp _ _).ne')).neg).smul hf.der

noncomputable def cut_velocity_dual (L : Phase →L[ℝ] ℝ) :=
  (InnerProductSpace.toDual ℝ Pos).symm (L.comp (ContinuousLinearMap.inr ℝ Pos Pos))

theorem cut_velocity_dual_smooth : ContDiff ℝ 1 cut_velocity_dual := by
  let A := ContinuousLinearMap.inr ℝ Pos Pos
  have h : ContDiff ℝ 1 (fun L : Phase →L[ℝ] ℝ => L.comp A) :=
    contDiff_id.clm_comp contDiff_const
  exact (InnerProductSpace.toDual ℝ Pos).symm.toContinuousLinearEquiv.contDiff.comp h

theorem cut_moving_score_eq {f : ℝ → Phase → ℝ} (t : ℝ) (z : Phase)
    (hp : 0 < f t z) (hd : Differentiable ℝ (f t)) :
    velocityScore f t z = (f t z)⁻¹ • cut_velocity_dual (fderiv ℝ (f t) z) := by
  let A := ContinuousLinearMap.inr ℝ Pos Pos
  have hz : HasFDerivAt (fun w : Pos => (z.1,w)) A z.2 :=
    (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
  have h : HasFDerivAt (fun w : Pos => f t (z.1,w)) ((fderiv ℝ (f t) z).comp A) z.2 :=
    (hd z).hasFDerivAt.comp z.2 hz
  have hl := h.log (show f t (z.1,z.2) ≠ 0 from hp.ne')
  rw [velocityScore_of_pos f t z hp]
  unfold gradient
  rw [hl.fderiv, map_smul]
  rfl

theorem cut_moving_score {T : ℝ} {f : ℝ → Phase → ℝ} (hT : 0 < T)
    (hc : ContinuousOn (Function.uncurry f) (profileTimeInterval T ×ˢ univ))
    (h : UniformSchwartz T f) (hp : ∀ t ∈ profileTimeInterval T, ∀ z, 0 < f t z) :
    CutParam (fun t => velocityScore f (flowClamp T t)) := by
  obtain ⟨hF,hD⟩ := cut_moving_schwartz hT hc h
  have hi := cut_param_inverse hF (fun t => hp _ (flowClamp_mem hT t))
  have hv := cut_param_map hD cut_velocity_dual_smooth
  have he : (fun t => velocityScore f (flowClamp T t)) = fun t z =>
      (f (flowClamp T t) z)⁻¹ • cut_velocity_dual (fderiv ℝ (f (flowClamp T t)) z) := by
    funext t z
    exact cut_moving_score_eq _ _ (hp _ (flowClamp_mem hT t) z) (hF.diff t)
  rw [he]
  exact cut_param_map₂ hi hv (fun p => p.1 • p.2) (contDiff_fst.smul contDiff_snd)

end RieszChaos.ProofsB
