module
public import RepulsiveChaos.Likelihood.Outer.ChainAverage
public import RepulsiveChaos.Likelihood.Outer.ChainAlgebra

/-! A05: conversion of the actual path to fixed-base reference marks. -/

@[expose] public section
namespace RepulsiveChaos
open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

/-- Differentiation of a particle pulled back to its reference mark at time
t. At t its sole derivative is the velocity force discrepancy. -/
theorem outer_base_path_deriv {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ ψ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) {a b t : ℝ} (ht : t ∈ Ioo a b)
    (hsub : Ioo a b ⊆ paddedWindow T pad)
    (heq : ∀ r ∈ Ioo a b, ∀ s ∈ Ioo a b, φ r s = ψ r s)
    {G : ℝ → Pos → Pos} {L : NNReal}
    (hGc : Continuous (Function.uncurry (vlasovField G)))
    (hGd : ∀ s, Differentiable ℝ (vlasovField G s))
    (hGD : Continuous (fun p : ℝ × Phase => fderiv ℝ (vlasovField G p.1) p.2))
    (hGL : ∀ s z, ‖fderiv ℝ (vlasovField G s) z‖ ≤ L)
    (hψ : IsTimeDepFlow (vlasovField G) ψ)
    {w : ℝ → Phase} {F : Pos} (hw : HasDerivAt w ((w t).2,F) t) :
    HasDerivAt (fun u => φ t u (w u)) (0,F-E f t (w t).1) t := by
  have htW := hsub ht
  have hev : (fun u => ψ u t (w t)) =ᶠ[𝓝 t] (fun u => φ u t (w t)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    rw [heq u hu t ht]
  have hv := (hψ.deriv t (w t) t).congr_of_eventuallyEq hev.symm
  rw [hψ.self] at hv
  have hv' := hφ.deriv t htW t htW (w t)
  rw [hφ.self t htW] at hv'
  have hfield : vlasovField G t (w t) = ((w t).2,E f t (w t).1) := hv.unique hv'
  have hi := (hasFDerivAt_timedepFlow_initial hGc hGd hGD hGL hψ t).2 t (w t)
  rw [flow_fderiv_self hψ,ContinuousLinearMap.id_apply,hfield] at hi
  have hh := hi.comp_hasDerivAt t ((hasDerivAt_id t).prodMk hw)
  have hd : HasDerivAt (fun u => ψ t u (w u)) (0,F-E f t (w t).1) t := by
    convert hh using 1
    · rfl
    · rw [ContinuousLinearMap.coprod_apply]
      change (0,F-E f t (w t).1) = ((1 : ℝ →L[ℝ] ℝ).smulRight (-((w t).2,E f t (w t).1))) 1 + ((w t).2,F)
      apply Prod.ext <;> simp [sub_eq_add_neg,add_comm]
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
  rw [heq t ht u hu]

/-- An exact relation between the two mark-pair directional derivatives and
the actual middle gradient. Symmetry supplies the second orientation. -/
theorem outer_pair_gradient_eval {P : PairPhase → ℝ}
    (hsymm : ∀ z z' : Phase, P (z,z') = P (z',z))
    {z z' : Phase} {D : PairDual} (hD : HasFDerivAt P D (z,z')) (v v' : Pos) :
    D ((0,v),(0,v')) =
      inner ℝ (gradient (fun w : Pos => P ((z.1,w),z')) z.2) v +
      inner ℝ (gradient (fun w : Pos => P ((z'.1,w),z)) z'.2) v' := by
  let L₁ : Pos →L[ℝ] PairPhase :=
    (ContinuousLinearMap.inl ℝ Phase Phase).comp (ContinuousLinearMap.inr ℝ Pos Pos)
  let L₂ : Pos →L[ℝ] PairPhase :=
    (ContinuousLinearMap.inr ℝ Phase Phase).comp (ContinuousLinearMap.inr ℝ Pos Pos)
  have h1 : HasFDerivAt (fun w : Pos => P ((z.1,w),z')) (D.comp L₁) z.2 := by
    have h := (hasFDerivAt_prodMk_left (𝕜:=ℝ) z z').comp z.2
      (hasFDerivAt_prodMk_right (𝕜:=ℝ) z.1 z.2)
    exact hD.comp z.2 h
  have h2 : HasFDerivAt (fun w : Pos => P ((z'.1,w),z)) (D.comp L₂) z'.2 := by
    have h := (hasFDerivAt_prodMk_right (𝕜:=ℝ) z z').comp z'.2
      (hasFDerivAt_prodMk_right (𝕜:=ℝ) z'.1 z'.2)
    have hh := hD.comp z'.2 h
    exact hh.congr_of_eventuallyEq (Eventually.of_forall fun w => hsymm (z'.1,w) z)
  have he1 : D ((0,v),0) = inner ℝ (gradient (fun w : Pos => P ((z.1,w),z')) z.2) v := by
    have h := congrArg (fun l : VelDual => l v) (toDual_gradient (𝕜:=ℝ) (f:=fun w : Pos => P ((z.1,w),z')) (x:=z.2))
    rw [h1.fderiv] at h
    exact h.symm
  have he2 : D (0,(0,v')) = inner ℝ (gradient (fun w : Pos => P ((z'.1,w),z)) z'.2) v' := by
    have h := congrArg (fun l : VelDual => l v') (toDual_gradient (𝕜:=ℝ) (f:=fun w : Pos => P ((z'.1,w),z)) (x:=z'.2))
    rw [h2.fderiv] at h
    exact h.symm
  rw [← he1,← he2,← map_add]
  congr 1
  simp [Prod.add_def]

end RepulsiveChaos
