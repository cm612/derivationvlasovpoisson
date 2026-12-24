module
public import RepulsiveChaos.Likelihood.Outer.A05Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Partial

/-! A05: combine continuous partial derivatives in time and the marks. -/

@[expose] public section
namespace RepulsiveChaos
open Filter Set Topology Asymptotics MeasureTheory
open scoped ENNReal

theorem outer_chain_joint {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Q : ℝ → H → ℝ) (D : ℝ → H → H →L[ℝ] ℝ) (d : ℝ → H → ℝ)
    {t : ℝ} {X : ℝ → H} {x' : H}
    (hx : HasDerivAt X x' t)
    (hD : ∀ᶠ p in 𝓝 (t,X t), HasFDerivAt (Q p.1) (D p.1 p.2) p.2)
    (hDc : ContinuousAt (Function.uncurry D) (t,X t))
    (hd : ∀ᶠ p in 𝓝 (t,X t), HasDerivAt (fun u => Q u p.2) (d p.1 p.2) p.1)
    (hdc : ContinuousAt (Function.uncurry d) (t,X t)) :
    HasDerivAt (fun u => Q u (X u)) (d t (X t)+D t (X t) x') t := by
  let d₁ : ℝ → H → ℝ →L[ℝ] ℝ := fun u p => (1 : ℝ →L[ℝ] ℝ).smulRight (d u p)
  have hd₁ : ∀ᶠ p in 𝓝 (t,X t), HasFDerivAt (fun u => Q u p.2) (d₁ p.1 p.2) p.1 :=
    hd.mono fun p hp => hp.hasFDerivAt
  have hd₁c : ContinuousAt (Function.uncurry d₁) (t,X t) := by
    let L : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) := (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ ℝ) (1 : ℝ →L[ℝ] ℝ)
    exact L.continuous.continuousAt.comp hdc
  have hQ := (hasStrictFDerivAt_uncurry_coprod (f:=Q) (f₁:=d₁) (f₂:=D) hd₁ hD hd₁c hDc).hasFDerivAt
  have hcurve : HasDerivAt (fun u => (u,X u)) (1,x') t := (hasDerivAt_id t).prodMk hx
  have hh := hQ.comp_hasDerivAt t hcurve
  convert hh using 1
  · rfl
  · rw [ContinuousLinearMap.coprod_apply]
    change d t (X t) + D t (X t) x' = ((1 : ℝ →L[ℝ] ℝ).smulRight (d t (X t))) 1 + D t (X t) x'
    simp

end RepulsiveChaos
