module

public import RieszChaos.ProofsB.Mid.MidN7IJJK

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- N7 last column: after moving the j derivative onto the score,
the first derivative of p in the linear response cancels in k.
The second chord of p has first j-row M₁. The remaining A² first
moment costs C₂², so the final fully integrated projection is κXD/N. -/
theorem mid_N7_ijk {X J Y : Type} [MeasurableSpace X] [MeasurableSpace J] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure J} {ρ : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (a : X→J→ℝ) (A : X→Pos) (F V R : X×J→Y→ℝ)
    (ham : Measurable (Function.uncurry a)) (hAm : Measurable A)
    (hFm : Measurable (Function.uncurry F)) (hRm : Measurable (Function.uncurry R))
    {N : ℕ} (hN : 0<N) {B BA C C₂ M₁ κ : ℝ}
    (hB : 0≤B) (hBA : 0≤BA) (hC : 0≤C) (hC₂ : 0≤C₂) (hM₁ : 0≤M₁) (hκ : 0≤κ)
    (ha0 : ∀ x j,0≤a x j) (haB : ∀ x j,a x j≤B) (hAb : ∀ x,‖A x‖≤BA)
    (hA : ∫ x,‖A x‖^2 ∂μ≤C₂^2)
    (ha : ∀ x,∫ j,a x j ∂ν≤‖A x‖^2*M₁/(N:ℝ)^2)
    (hF0 : ∀ q y,0≤F q y) (hFb : ∀ q y,F q y≤C)
    (hFr : ∀ q,∫ y,F q y^2 ∂ρ≤κ^2)
    (hR : ∀ q y,|R q y|≤a q.1 q.2*F q y)
    (hcancel : ∀ y,(∫ q,V q y ∂(μ.prod ν))=∫ q,R q y ∂(μ.prod ν)) :
    ∫ y,(∫ q,V q y ∂(μ.prod ν))^2 ∂ρ≤(κ*C₂^2*M₁/(N:ℝ)^2)^2 := by
  have hAint : Integrable (fun x=>‖A x‖^2) μ :=
    (integrable_const (BA^2)).mono' (hAm.norm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hAb x) 2)
  have haint : Integrable (Function.uncurry a) (μ.prod ν) :=
    (integrable_const B).mono' ham.aestronglyMeasurable (ae_of_all _ fun q=>by
      change ‖a q.1 q.2‖≤B; rw [Real.norm_eq_abs,abs_of_nonneg (ha0 q.1 q.2)]; exact haB q.1 q.2)
  have haL : ∫ q,Function.uncurry a q ∂(μ.prod ν)≤C₂^2*M₁/(N:ℝ)^2 := by
    rw [integral_prod _ haint]
    have H := integral_mono haint.integral_prod_left (hAint.const_mul (M₁/(N:ℝ)^2))
      (fun x=>(ha x).trans_eq (by ring))
    rw [integral_const_mul] at H
    exact H.trans ((mul_le_mul_of_nonneg_left hA (by positivity : 0≤M₁/(N:ℝ)^2)).trans_eq (by ring))
  simp_rw [hcancel]
  have H := mid_dominated_projection_l2 (Function.uncurry a) F R ham hFm hRm hB hC
    (by positivity : 0≤C₂^2*M₁/(N:ℝ)^2) hκ (fun q=>ha0 q.1 q.2) (fun q=>haB q.1 q.2)
    hF0 hFb hR haL hFr
  exact H.trans_eq (by ring)

end RieszChaos.ProofsB
