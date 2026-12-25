module
public import RieszChaos.ProofsB.InfoData.PerturbDerivativeInterpolation
public import RieszChaos.ProofsB.InfoData.PerturbScoreAlgebra

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter Metric Topology

/-- Parameter continuity of the velocity score follows already from
uniform value continuity and uniform phase Hessian bounds, with no
third joint differentiation. -/
theorem w1_variant_velocity_parameter_continuity (g : ℝ→ℝ→Phase→ℝ) (t : ℝ) (z : Phase)
    {r C H : ℝ} (hr : 0<r) (hC : 0≤C) (hH : 0≤H)
    (hp : ∀ s∈Ioo (-r) r,0<g s t z)
    (hd : ∀ s∈Ioo (-r) r,Differentiable ℝ (g s t))
    (hvalue : ∀ s∈Ioo (-r) r,∀ y,‖g s t y-g 0 t y‖≤C*|s|)
    (hgrad : ∀ s∈Ioo (-r) r,∀ x y,‖fderiv ℝ (g s t) y-fderiv ℝ (g s t) x‖≤H*‖y-x‖) :
    ContinuousAt (fun s=>velocityScore (g s) t z) 0 := by
  have h0 : (0:ℝ)∈Ioo (-r) r := ⟨by linarith,hr⟩
  have hU := isOpen_Ioo.mem_nhds h0
  have hc : ContinuousAt (fun s=>g s t z) 0 := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    have e : 0<ε/(C+1) := by positivity
    refine ⟨min r (ε/(C+1)),lt_min hr e,?_⟩
    intro s hs
    rw [Real.dist_eq,sub_zero] at hs
    have hs' : s∈Ioo (-r) r := abs_lt.mp (hs.trans_le (min_le_left _ _))
    rw [dist_eq_norm]
    apply (hvalue s hs' z).trans_lt
    have h := (lt_div_iff₀ (by positivity : 0<C+1)).mp (hs.trans_le (min_le_right _ _))
    nlinarith [abs_nonneg s]
  have hDc : ContinuousAt (fun s=>fderiv ℝ (g s t) z) 0 := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    let d := ε/(4*(H+1))
    have hd0 : 0<d := by unfold d; positivity
    have hHd : 2*H*d≤ε/2 := by
      unfold d
      rw [←mul_div_assoc]
      apply (div_le_iff₀ (by positivity : 0<4*(H+1))).2
      nlinarith
    let e := ε*d/(8*(C+1))
    have he : 0<e := by unfold e; positivity
    refine ⟨min r e,lt_min hr he,?_⟩
    intro s hs
    rw [Real.dist_eq,sub_zero] at hs
    have hs' : s∈Ioo (-r) r := abs_lt.mp (hs.trans_le (min_le_left _ _))
    let q := g s t-g 0 t
    have hq (y : Phase) : DifferentiableAt ℝ q y := ((hd s hs').sub (hd 0 h0)) y
    have hqv (y : Phase) (hy : y∈closedBall z d) : ‖q y‖≤C*|s| := hvalue s hs' y
    have hqL (y : Phase) (hy : y∈closedBall z d) : ‖fderiv ℝ q y-fderiv ℝ q z‖≤(2*H)*‖y-z‖ := by
      dsimp [q]
      rw [fderiv_sub (hd s hs' y) (hd 0 h0 y),fderiv_sub (hd s hs' z) (hd 0 h0 z)]
      have heq : fderiv ℝ (g s t) y-fderiv ℝ (g 0 t) y-
        (fderiv ℝ (g s t) z-fderiv ℝ (g 0 t) z)=
        (fderiv ℝ (g s t) y-fderiv ℝ (g s t) z)-(fderiv ℝ (g 0 t) y-fderiv ℝ (g 0 t) z) := by abel
      rw [heq]
      exact (norm_sub_le _ _).trans (by linarith [hgrad s hs' z y,hgrad 0 h0 z y])
    have Hq := w1_derivative_interpolation hd0 (by positivity : 0≤C*|s|) (by positivity : 0≤2*H)
      (fun y _=>hq y) hqv hqL
    rw [show fderiv ℝ q z=fderiv ℝ (g s t) z-fderiv ℝ (g 0 t) z from fderiv_sub (hd s hs' z) (hd 0 h0 z)] at Hq
    rw [dist_eq_norm]
    apply Hq.trans_lt
    have he' : |s|<e := hs.trans_le (min_le_right _ _)
    have he'' := (lt_div_iff₀ (by positivity : 0<8*(C+1))).mp (show |s|<ε*d/(8*(C+1)) from he')
    have h1 : 2*(C*|s|)/d<ε/2 := by
      apply (div_lt_iff₀ hd0).mpr
      nlinarith [abs_nonneg s,mul_nonneg hε.le hd0.le]
    linarith
  let I := ContinuousLinearMap.inr ℝ Pos Pos
  let A (s : ℝ) : Pos→L[ℝ]ℝ := (g s t z)⁻¹ • (fderiv ℝ (g s t) z).comp I
  have hac : ContinuousAt A 0 := (hc.inv₀ (hp 0 h0).ne').smul (hDc.clm_comp continuousAt_const)
  have he (s : ℝ) (hs : s∈Ioo (-r) r) :
      (InnerProductSpace.toDual ℝ Pos).symm (A s)=velocityScore (g s) t z := by
    have H' := (hd s hs z).hasFDerivAt.log (hp s hs).ne'
    apply (InnerProductSpace.toDual ℝ Pos).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    change A s=innerSL ℝ (velocityScore (g s) t z)
    rw [w1_velocity_score_dual (hp s hs) H']
    unfold A
    ext w
    rfl
  apply ((InnerProductSpace.toDual ℝ Pos).symm.continuous.continuousAt.comp hac).congr_of_eventuallyEq
  filter_upwards [hU] with s hs
  exact (he s hs).symm

end RieszChaos.ProofsB
