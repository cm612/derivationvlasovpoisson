module

public import RieszChaos.ProofsB.Mid.MidN7Empty

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- N7 column k, at fixed i. The linear response vanishes after
integrating the centered impulse, since the outer force and derivative
at the original velocity do not see k. The second-chord envelope then
costs the A² first row, not the supremum of A. -/
theorem mid_N7_k {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A : X→Pos) (L : Y→Pos →L[ℝ] ℝ) (V R Q : X→Y→ℝ)
    (hAm : Measurable A) (hRm : Measurable (Function.uncurry R))
    (hQm : Measurable (Function.uncurry Q))
    {N : ℕ} (hN : 0<N) {B C C₂ M : ℝ}
    (hB : 0≤B) (hC : 0≤C) (hC₂ : 0≤C₂) (hM : 0≤M)
    (hAb : ∀ k,‖A k‖≤B) (hAc : ∫ k,A k ∂μ=0)
    (hAr : ∫ k,‖A k‖^2 ∂μ≤C₂^2)
    (hQ0 : ∀ k y,0≤Q k y) (hQb : ∀ k y,Q k y≤C)
    (hQr : ∀ k,∫ y,Q k y^2 ∂ν≤M^2)
    (hR : ∀ k y,|R k y|≤((N:ℝ)⁻¹)^2*‖A k‖^2*Q k y)
    (he : ∀ k y,V k y=L y (A k)+R k y) :
    ∫ y,(∫ k,V k y ∂μ)^2 ∂ν≤(C₂^2*M/(N:ℝ)^2)^2 := by
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  let a (k : X) := ((N:ℝ)⁻¹)^2*‖A k‖^2
  have ham : Measurable a := (hAm.norm.pow_const 2).const_mul _
  have ha0 (k : X) : 0≤a k := by unfold a; positivity
  have hab (k : X) : a k≤((N:ℝ)⁻¹)^2*B^2 := by
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hAb k) 2) (sq_nonneg _)
  have hAL : Integrable (fun k=>‖A k‖^2) μ :=
    (integrable_const (B^2)).mono' (hAm.norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun k=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hAb k) 2)
  have haL : ∫ k,a k ∂μ≤((N:ℝ)⁻¹)^2*C₂^2 := by
    unfold a
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hAr (sq_nonneg _)
  have hAi : Integrable A μ :=
    (integrable_const B).mono' hAm.aestronglyMeasurable (ae_of_all _ hAb)
  have hproj (y : Y) : ∫ k,V k y ∂μ=∫ k,R k y ∂μ := by
    have hRI : Integrable (fun k=>R k y) μ :=
      (integrable_const (((N:ℝ)⁻¹)^2*B^2*C)).mono'
        (hRm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (ae_of_all _ fun k=>by rw [Real.norm_eq_abs]; exact (hR k y).trans (mul_le_mul (hab k) (hQb k y) (hQ0 k y) (by positivity)))
    simp_rw [he]
    rw [integral_add ((L y).integrable_comp hAi) hRI, (L y).integral_comp_comm hAi, hAc,map_zero,zero_add]
  simp_rw [hproj]
  have H := mid_dominated_projection_l2 a Q R ham hQm hRm
    (B:=((N:ℝ)⁻¹)^2*B^2) (L:=((N:ℝ)⁻¹)^2*C₂^2) (R:=M)
    (by positivity) hC (by positivity) hM ha0 hab hQ0 hQb hR haL hQr
  exact H.trans_eq (by ring)

end RieszChaos.ProofsB
