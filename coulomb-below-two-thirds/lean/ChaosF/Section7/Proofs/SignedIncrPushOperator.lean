module
public import ChaosF.Section7.Proofs.SignedIncrSignedSpatialBound
public import ChaosF.Section7.Proofs.SignedIncrAmplitudeCompare
public import ChaosF.Section7.Proofs.SignedIncrSmoothAmplitude
public import ChaosF.Section7.Proofs.SignedIncrQuarterInverse

@[expose] public section
namespace ChaosF.S7
open Set Metric S6
open CoulombCutoff (Pos)
open scoped NNReal RealInnerProductSpace

noncomputable def signedIncrPushOperator (φ : Pos → Pos) (A : Pos → Pos →L[ℝ] Pos) :
    Pos → Pos →L[ℝ] Pos :=
  (ball (0:Pos) 2).indicator fun y =>
    let x := Function.invFunOn φ (ball (0:Pos) 3) y
    frozenRecipJacobian (fderiv ℝ φ x) • A x

theorem signed_incr_transported_operator_eq (φ : Pos → Pos) (b : Pos → ℝ)
    (Q V : Pos → Pos) :
    signedIncrTransported φ b Q V =
      signedIncrPushOperator φ (fun x => b x • ((innerSL ℝ (Q x)).smulRight (V x))) := by
  unfold signedIncrTransported signedIncrPushOperator
  dsimp only
  congr 1
  funext y
  unfold frozenPushDensity frozenRecipJacobian
  dsimp only
  rw [smul_smul,div_eq_mul_inv,mul_comm]

/-- The quarter-distortion push is measurable for a continuous source
amplitude. The Jacobian needs only the general measurability of
Fréchet derivatives. -/
theorem signed_incr_push_operator_measurable (φ : Pos → Pos) (A : Pos → Pos →L[ℝ] Pos)
    (ha : ApproximatesLinearOn φ (ContinuousLinearMap.id ℝ Pos) (ball (0:Pos) 3) (1/4:ℝ≥0))
    (hc : dist (φ 0) 0 ≤ 1/8)
    (hA : ContinuousOn A (ball (0:Pos) 3)) : Measurable (signedIncrPushOperator φ A) := by
  classical
  obtain ⟨_,_,hg,hgc,_⟩ := signed_incr_quarter_inverse φ ha hc
  let U := ball (0:Pos) 3
  let V := ball (0:Pos) 2
  let g := Function.invFunOn φ U
  let g' := V.indicator g
  let A' := U.indicator A
  have hg' : Measurable g' := by
    have he : g'=V.piecewise g (fun _ => 0) := by
      funext x
      by_cases hx : x∈V <;> simp [g',hx]
    rw [he]
    exact ContinuousOn.measurable_piecewise hgc continuousOn_const measurableSet_ball
  have hA' : Measurable A' := by
    have he : A'=U.piecewise A (fun _ => 0) := by
      funext x
      by_cases hx : x∈U <;> simp [A',hx]
    rw [he]
    exact ContinuousOn.measurable_piecewise hA continuousOn_const measurableSet_ball
  have hJ : Measurable (fun x => frozenRecipJacobian (fderiv ℝ φ (g' x))) :=
    ((ContinuousLinearMap.continuous_det.measurable.comp
      ((measurable_fderiv ℝ φ).comp hg')).abs).inv
  have hh := (hJ.smul (hA'.comp hg')).indicator (measurableSet_ball : MeasurableSet V)
  have hEq : signedIncrPushOperator φ A =
      V.indicator (fun x => frozenRecipJacobian (fderiv ℝ φ (g' x)) • A' (g' x)) := by
    unfold signedIncrPushOperator
    change V.indicator (fun x => frozenRecipJacobian (fderiv ℝ φ (g x)) • A (g x))=_
    funext x
    by_cases hx : x ∈ V
    · rw [indicator_of_mem hx,indicator_of_mem hx,
        show g' x=g x from indicator_of_mem hx _,
        show A' (g x)=A (g x) from indicator_of_mem (hg hx) _]
    · rw [indicator_of_notMem hx,indicator_of_notMem hx]
  rw [hEq]
  exact hh

end ChaosF.S7
