module

public import RieszChaos.ProofsB.Mid.MidN7J
public import RieszChaos.ProofsB.Mid.MidDoubleProjection

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- N7 i,k column at fixed j: the integrated linear term has canceled
by centering in k. Its quadratic remainder, after the common velocity
translation, has first-row weight C₂²(h/r)M₁/N². With the force norm
taken in m first, no second-norm loss is needed for i or k. -/
theorem mid_N7_ik {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (a : X→ℝ) (F V R : X→Y→ℝ)
    (ham : Measurable a) (hFm : Measurable (Function.uncurry F)) (hRm : Measurable (Function.uncurry R))
    {N : ℕ} (hN : 0<N) {B C C₂ M₁ q κ : ℝ}
    (hB : 0≤B) (hC : 0≤C) (hC₂ : 0≤C₂) (hM₁ : 0≤M₁) (hq : 0≤q) (hκ : 0≤κ)
    (ha0 : ∀ x,0≤a x) (haB : ∀ x,a x≤B)
    (hF0 : ∀ x y,0≤F x y) (hFb : ∀ x y,F x y≤C)
    (hFr : ∀ x,∫ y,F x y^2 ∂ν≤κ^2)
    (hR : ∀ x y,|R x y|≤a x*F x y)
    (hcancel : ∀ y,(∫ x,V x y ∂μ)=∫ x,R x y ∂μ)
    (hweight : ∫ x,a x ∂μ≤C₂^2*q*M₁/(N:ℝ)^2) :
    ∫ y,(∫ x,V x y ∂μ)^2 ∂ν≤(κ*C₂^2*q*M₁/(N:ℝ)^2)^2 := by
  simp_rw [hcancel]
  have H := mid_dominated_projection_l2 a F R ham hFm hRm hB hC
    (by positivity : 0≤C₂^2*q*M₁/(N:ℝ)^2) hκ ha0 haB hF0 hFb hR hweight hFr
  exact H.trans_eq (by ring)

end RieszChaos.ProofsB
