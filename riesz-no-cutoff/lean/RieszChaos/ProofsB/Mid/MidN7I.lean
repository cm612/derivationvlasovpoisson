module

public import RieszChaos.ProofsB.Mid.MidN7K
public import RieszChaos.ProofsB.Mid.MidProjectionIBP

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- N7 i-column: integrate the linear response by parts and estimate the
quadratic remainder using the A² row rather than a pointwise bound.
The explicit linear projection bound is the required velocity-IBP
input involving the derivative of A and the score. -/
theorem mid_N7_i {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A : X→Pos) (V L R Q : X→Y→ℝ)
    (hAm : Measurable A) (hLm : Measurable (Function.uncurry L)) (hRm : Measurable (Function.uncurry R))
    (hQm : Measurable (Function.uncurry Q))
    {N : ℕ} (hN : 0<N) {B C E C₂ M P : ℝ}
    (hB : 0≤B) (hC : 0≤C) (hC₂ : 0≤C₂) (hM : 0≤M) (hP : 0≤P)
    (hAb : ∀ i,‖A i‖≤B) (hAr : ∫ i,‖A i‖^2 ∂μ≤C₂^2) (hLb : ∀ i y,|L i y|≤E)
    (hQ0 : ∀ i y,0≤Q i y) (hQb : ∀ i y,Q i y≤C)
    (hQr : ∀ i,∫ y,Q i y^2 ∂ν≤M^2)
    (hR : ∀ i y,|R i y|≤((N:ℝ)⁻¹)^2*‖A i‖^2*Q i y)
    (he : ∀ i y,V i y=L i y+R i y)
    (hlinear : ∫ y,(∫ i,L i y ∂μ)^2 ∂ν≤P^2) :
    ∫ y,(∫ i,V i y ∂μ)^2 ∂ν≤2*(P+C₂^2*M/(N:ℝ)^2)^2 := by
  let a (i : X) := ((N:ℝ)⁻¹)^2*‖A i‖^2
  have ham : Measurable a := (hAm.norm.pow_const 2).const_mul _
  have ha0 (i : X) : 0≤a i := by unfold a; positivity
  have hab (i : X) : a i≤((N:ℝ)⁻¹)^2*B^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hAb i) 2) (sq_nonneg _)
  have haL : ∫ i,a i ∂μ≤((N:ℝ)⁻¹)^2*C₂^2 := by
    unfold a
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hAr (sq_nonneg _)
  have H := mid_dominated_projection_l2 a Q R ham hQm hRm
    (B:=((N:ℝ)⁻¹)^2*B^2) (L:=((N:ℝ)⁻¹)^2*C₂^2) (R:=M)
    (by positivity) hC (by positivity) hM ha0 hab hQ0 hQb hR haL hQr
  let E' := ((N:ℝ)⁻¹)^2*B^2*C
  have hRb (i : X) (y : Y) : |R i y|≤E' :=
    (hR i y).trans (mul_le_mul (hab i) (hQb i y) (hQ0 i y) (by positivity))
  have hbounded {Z : Type} [MeasurableSpace Z] (ρ : Measure Z) [IsProbabilityMeasure ρ]
      (f : Z→ℝ) (hm : Measurable f) (K : ℝ) (hb : ∀ z,|f z|≤K) : Integrable f ρ :=
    (integrable_const K).mono' hm.aestronglyMeasurable (ae_of_all _ fun z=>by simpa [Real.norm_eq_abs] using hb z)
  have hproj (y : Y) : ∫ i,V i y ∂μ=(∫ i,L i y ∂μ)+(∫ i,R i y ∂μ) := by
    simp_rw [he]
    exact integral_add (hbounded μ _ (hLm.comp (measurable_id.prodMk measurable_const)) E (fun i=>hLb i y))
      (hbounded μ _ (hRm.comp (measurable_id.prodMk measurable_const)) E' (fun i=>hRb i y))
  have hSq (W : X→Y→ℝ) (hm : Measurable (Function.uncurry W)) (K : ℝ) (hW : ∀ i y,|W i y|≤K) :
      Integrable (fun y=>(∫ i,W i y ∂μ)^2) ν := by
    have hm' : Measurable (fun y=>∫ i,W i y ∂μ) :=
      (hm.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
    refine hbounded ν _ (hm'.pow_const 2) (K^2) (fun y=>?_ )
    rw [abs_of_nonneg (sq_nonneg _),←sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _) _ 2
    exact abs_integral_le_integral_abs.trans ((integral_mono
      (hbounded μ _ (hm.comp (measurable_id.prodMk measurable_const)) K (fun i=>hW i y)).abs
      (integrable_const K) (fun i=>hW i y)).trans_eq (by simp))
  have hI := hSq L hLm E hLb
  have hJ := hSq R hRm E' hRb
  simp_rw [hproj]
  have H' := integral_mono_of_nonneg (μ:=ν) (ae_of_all _ fun y=>sq_nonneg ((∫ i,L i y ∂μ)+(∫ i,R i y ∂μ)))
    ((hI.add hJ).const_mul 2) (ae_of_all _ fun y=>by
      change ((∫ i,L i y ∂μ)+(∫ i,R i y ∂μ))^2≤2*((∫ i,L i y ∂μ)^2+(∫ i,R i y ∂μ)^2)
      nlinarith [sq_nonneg ((∫ i,L i y ∂μ)-(∫ i,R i y ∂μ))])
  rw [integral_const_mul,integral_add' hI hJ] at H'
  refine H'.trans ?_
  have heq : (((N:ℝ)⁻¹)^2*C₂^2*M)^2=(C₂^2*M/(N:ℝ)^2)^2 := by ring
  rw [heq] at H
  have hq : 0≤C₂^2*M/(N:ℝ)^2 := by positivity
  nlinarith [mul_nonneg hP hq]

end RieszChaos.ProofsB
