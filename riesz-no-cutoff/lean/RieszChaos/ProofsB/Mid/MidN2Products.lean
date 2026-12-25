module

public import RieszChaos.ProofsB.N2.N2Main

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Set MeasureTheory
open scoped ENNReal NNReal
set_option backward.isDefEq.respectTransparency false

/-- Cauchy-Schwarz in real row integrals using exactly the L² bounds
already proved in N2. No separate measurability input is needed
because nonnegative functions are square roots of their squares. -/
theorem mid_row_product_bound {X : Type} [MeasurableSpace X] {μ : Measure X}
    (a b : X→ℝ) (ha : ∀ x,0≤a x) (hb : ∀ x,0≤b x)
    (haI : Integrable (fun x=>a x^2) μ) (hbI : Integrable (fun x=>b x^2) μ)
    {A B : ℝ} (hA : 0≤A) (hB : 0≤B)
    (hAr : Real.sqrt (∫ x,a x^2 ∂μ)≤A) (hBr : Real.sqrt (∫ x,b x^2 ∂μ)≤B) :
    Integrable (fun x=>a x*b x) μ ∧ ∫ x,a x*b x ∂μ≤A*B := by
  have ham : AEStronglyMeasurable a μ := by
    refine haI.aestronglyMeasurable.aemeasurable.sqrt.aestronglyMeasurable.congr (ae_of_all _ fun x=>?_)
    exact (Real.sqrt_sq (ha x))
  have hbm : AEStronglyMeasurable b μ := by
    refine hbI.aestronglyMeasurable.aemeasurable.sqrt.aestronglyMeasurable.congr (ae_of_all _ fun x=>?_)
    exact (Real.sqrt_sq (hb x))
  have ha₂ := (memLp_two_iff_integrable_sq ham).mpr haI
  have hb₂ := (memLp_two_iff_integrable_sq hbm).mpr hbI
  have hpq : Real.HolderConjugate 2 2 := Real.HolderConjugate.two_two
  have H := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ) hpq (ae_of_all _ ha) (ae_of_all _ hb)
    (by simpa using ha₂) (by simpa using hb₂)
  refine ⟨ha₂.integrable_mul hb₂,?_⟩
  have heq (g : X→ℝ) : (∫ x,g x^(2:ℝ) ∂μ) = ∫ x,g x^2 ∂μ := by
    congr 1
    funext x
    rw [Real.rpow_two]
  rw [heq a,heq b] at H
  have hpow : (1:ℝ)/2=1/2 := rfl
  rw [←Real.sqrt_eq_rpow,←Real.sqrt_eq_rpow] at H
  exact H.trans (mul_le_mul hAr hBr (Real.sqrt_nonneg _) hA)

/-- Two-sided product of N2 A and U=L⁻¹ LU, with the exact C₂²/L
scale. For C₂=√L B^d this is B^(2d), as needed by N4. -/
theorem mid_N2_AU_rows {μ : Measure Phase} {A U : Phase→Phase→Pos}
    {C₂ L : ℝ} (hC₂ : 0≤C₂) (hL : 0<L)
    (hA : N2.RowL2Bound μ A C₂) (hU : N2.RowL2Bound μ U C₂) :
    (∀ i,Integrable (fun k=>‖A i k‖*‖(L⁻¹) • U i k‖) μ ∧
      ∫ k,‖A i k‖*‖(L⁻¹) • U i k‖ ∂μ≤C₂^2/L) ∧
    (∀ k,Integrable (fun i=>‖A i k‖*‖(L⁻¹) • U i k‖) μ ∧
      ∫ i,‖A i k‖*‖(L⁻¹) • U i k‖ ∂μ≤C₂^2/L) := by
  have H {X : Type} [MeasurableSpace X] (ρ : Measure X) (a b : X→Pos)
      (haI : Integrable (fun x=>‖a x‖^2) ρ)
      (hbI : Integrable (fun x=>‖b x‖^2) ρ)
      (haR : Real.sqrt (∫ x,‖a x‖^2 ∂ρ)≤C₂)
      (hbR : Real.sqrt (∫ x,‖b x‖^2 ∂ρ)≤C₂) :
      Integrable (fun x=>‖a x‖*‖(L⁻¹) • b x‖) ρ ∧
        ∫ x,‖a x‖*‖(L⁻¹) • b x‖ ∂ρ≤C₂^2/L := by
    obtain ⟨hi,hv⟩ := mid_row_product_bound (fun x=>‖a x‖) (fun x=>‖b x‖)
      (fun _=>norm_nonneg _) (fun _=>norm_nonneg _) haI hbI hC₂ hC₂ haR hbR
    have he : (fun x=>‖a x‖*‖(L⁻¹) • b x‖)=fun x=>L⁻¹*(‖a x‖*‖b x‖) := by
      funext x
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hL)]
      ring
    rw [he,integral_const_mul]
    exact ⟨hi.const_mul _,(mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr hL.le)).trans_eq (by ring)⟩
  exact ⟨fun i=>H μ (A i) (U i) (hA.1 i) (hU.1 i) (hA.2.2.1 i) (hU.2.2.1 i),
    fun k=>H μ (fun i=>A i k) (fun i=>U i k) (hA.2.1 k) (hU.2.1 k) (hA.2.2.2 k) (hU.2.2.2 k)⟩

end RieszChaos.ProofsB
