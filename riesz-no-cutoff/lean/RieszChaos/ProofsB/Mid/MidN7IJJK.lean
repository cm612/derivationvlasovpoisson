module

public import RieszChaos.ProofsB.Mid.MidN7IK

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- N7 i,j and j,k column, with the other mark fixed. Precisely
the derivative first row in j and the impulse first row in i or k
give the weighted outer-force second norm. -/
theorem mid_N7_ij_jk {X J Y : Type} [MeasurableSpace X] [MeasurableSpace J] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure J} {ρ : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (a : X→J→ℝ) (A : X→Pos) (F V : X×J→Y→ℝ)
    (ham : Measurable (Function.uncurry a)) (hAm : Measurable A)
    (hFm : Measurable (Function.uncurry F)) (hVm : Measurable (Function.uncurry V))
    {N : ℕ} (hN : 0<N) {B BA C C₁ D κ : ℝ}
    (hB : 0≤B) (hBA : 0≤BA) (hC : 0≤C) (hC₁ : 0≤C₁) (hD : 0≤D) (hκ : 0≤κ)
    (ha0 : ∀ x j,0≤a x j) (haB : ∀ x j,a x j≤B) (hAb : ∀ x,‖A x‖≤BA)
    (hA : ∫ x,‖A x‖ ∂μ≤C₁) (ha : ∀ x,∫ j,a x j ∂ν≤‖A x‖*D/(N:ℝ))
    (hF0 : ∀ q y,0≤F q y) (hFb : ∀ q y,F q y≤C)
    (hFr : ∀ q,∫ y,F q y^2 ∂ρ≤κ^2)
    (hV : ∀ q y,|V q y|≤a q.1 q.2*F q y) :
    ∫ y,(∫ q,V q y ∂(μ.prod ν))^2 ∂ρ≤(κ*C₁*D/(N:ℝ))^2 := by
  have hAint : Integrable (fun x=>‖A x‖) μ :=
    (integrable_const BA).mono' hAm.norm.aestronglyMeasurable (ae_of_all _ fun x=>by simpa using hAb x)
  have haint : Integrable (Function.uncurry a) (μ.prod ν) :=
    (integrable_const B).mono' ham.aestronglyMeasurable (ae_of_all _ fun q=>by change ‖a q.1 q.2‖≤B; rw [Real.norm_eq_abs,abs_of_nonneg (ha0 q.1 q.2)]; exact haB q.1 q.2)
  have haL : ∫ q,a q.1 q.2 ∂(μ.prod ν)≤C₁*D/(N:ℝ) := by
    change (∫ q,Function.uncurry a q ∂(μ.prod ν))≤_
    rw [integral_prod _ haint]
    have H := integral_mono haint.integral_prod_left (hAint.const_mul (D/(N:ℝ)))
      (fun x=>(ha x).trans_eq (by ring))
    rw [integral_const_mul] at H
    exact H.trans ((mul_le_mul_of_nonneg_left hA (by positivity : 0≤D/(N:ℝ))).trans_eq (by ring))
  have H := mid_dominated_projection_l2 (Function.uncurry a) F V ham hFm hVm hB hC
    (by positivity : 0≤C₁*D/(N:ℝ)) hκ (fun q=>ha0 q.1 q.2) (fun q=>haB q.1 q.2)
    hF0 hFb hV haL hFr
  exact H.trans_eq (by ring)

end RieszChaos.ProofsB
