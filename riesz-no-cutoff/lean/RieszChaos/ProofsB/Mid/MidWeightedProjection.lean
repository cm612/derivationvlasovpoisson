module

public import RieszChaos.ProofsB.Mid.MidTranslatedFull

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Set MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

/-- Weighted projection inequality: if |D(x,j)| has uniform second
row norm R in j, integrating in x with nonnegative weight of total
mass L costs LR in the remaining second norm. This is the exact
N4 single-projection argument, not a sup bound in j. -/
theorem mid_weighted_projection_l2 {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (a : X→ℝ) (D : X→Y→ℝ) (ha : Measurable a)
    (hD : Measurable (Function.uncurry D))
    {B C L R : ℝ} (hB : 0≤B) (hC : 0≤C) (hL : 0≤L) (hR : 0≤R)
    (ha0 : ∀ x,0≤a x) (haB : ∀ x,a x≤B) (hDB : ∀ x j,|D x j|≤C)
    (haL : ∫ x,a x ∂μ≤L) (hDR : ∀ x,∫ j,D x j^2 ∂ν≤R^2) :
    ∫ j,(∫ x,a x*D x j ∂μ)^2 ∂ν≤(L*R)^2 := by
  have hbounded {Z : Type} [MeasurableSpace Z] (ρ : Measure Z) [IsProbabilityMeasure ρ]
      (g : Z→ℝ) (hg : Measurable g) (M : ℝ) (hgb : ∀ q,|g q|≤M) : Integrable g ρ :=
    (integrable_const M).mono' hg.aestronglyMeasurable (ae_of_all _ fun q=>by simpa [Real.norm_eq_abs] using hgb q)
  let A := ∫ x,a x ∂μ
  let F (j : Y) := ∫ x,a x*D x j ∂μ
  let Q (j : Y) := ∫ x,a x*D x j^2 ∂μ
  have hA0 : 0≤A := integral_nonneg ha0
  have haI := hbounded μ a ha B (fun x=>by rw [abs_of_nonneg (ha0 x)]; exact haB x)
  have hDcol (j : Y) : Measurable (fun x=>D x j) := hD.comp (measurable_id.prodMk measurable_const)
  have hDrow (x : X) : Measurable (fun j=>D x j) := hD.comp (measurable_const.prodMk measurable_id)
  have hFcol (j : Y) : Integrable (fun x=>a x*D x j) μ :=
    hbounded μ _ (ha.mul (hDcol j)) (B*C) (fun x=>by
      rw [abs_mul,abs_of_nonneg (ha0 x)]
      exact mul_le_mul (haB x) (hDB x j) (abs_nonneg _) hB)
  have hQcol (j : Y) : Integrable (fun x=>a x*D x j^2) μ :=
    hbounded μ _ (ha.mul ((hDcol j).pow_const 2)) (B*C^2) (fun x=>by
      rw [abs_of_nonneg (mul_nonneg (ha0 x) (sq_nonneg _))]
      exact mul_le_mul (haB x) (by rw [←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hDB x j) 2) (sq_nonneg _) hB)
  have hFbd (j : Y) : |F j|≤C*A := by
    refine abs_integral_le_integral_abs.trans ?_
    have H := integral_mono (hFcol j).abs (haI.const_mul C) (fun x=>by
      rw [abs_mul,abs_of_nonneg (ha0 x)]
      exact (mul_le_mul_of_nonneg_left (hDB x j) (ha0 x)).trans_eq (mul_comm _ _))
    rw [integral_const_mul] at H
    exact H
  have hCS (j : Y) : F j^2≤A*Q j := by
    by_cases hA : A=0
    · have H := hFbd j
      rw [hA,mul_zero] at H
      have hF0 : F j=0 := abs_eq_zero.mp (le_antisymm H (abs_nonneg _))
      simp [hA,hF0]
    · have hApos : 0<A := lt_of_le_of_ne hA0 (Ne.symm hA)
      let lam := F j/A
      have hpoly (x : X) : 0≤a x*D x j^2-2*lam*(a x*D x j)+lam^2*a x := by
        have H := mul_nonneg (ha0 x) (sq_nonneg (D x j-lam))
        nlinarith only [H]
      have H : 0≤∫ x,a x*D x j^2-2*lam*(a x*D x j)+lam^2*a x ∂μ := integral_nonneg hpoly
      have h1 : Integrable (fun x=>2*lam*(a x*D x j)) μ := (hFcol j).const_mul _
      have h2 : Integrable (fun x=>lam^2*a x) μ := haI.const_mul _
      have h3 : Integrable (fun x=>a x*D x j^2-2*lam*(a x*D x j)) μ := (hQcol j).sub h1
      rw [integral_add h3 h2,integral_sub (hQcol j) h1,integral_const_mul,integral_const_mul] at H
      change 0≤Q j-2*lam*F j+lam^2*A at H
      have hmul := mul_nonneg H hA0
      unfold lam at hmul
      have he : (Q j-2*(F j/A)*F j+(F j/A)^2*A)*A=A*Q j-(F j)^2 := by field_simp; ring
      rw [he] at hmul
      linarith
  have hFm : Measurable F := by
    have H : Measurable (fun p : Y×X=>a p.2*D p.2 p.1) :=
      (ha.comp measurable_snd).mul (hD.comp measurable_swap)
    exact (H.stronglyMeasurable.integral_prod_right' (ν:=μ)).measurable
  have hFi : Integrable (fun j=>F j^2) ν :=
    hbounded ν _ (hFm.pow_const 2) ((C*A)^2) (fun j=>by
      rw [abs_of_nonneg (sq_nonneg _),←sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hFbd j) 2)
  have hQprod : Integrable (fun p : X×Y=>a p.1*D p.1 p.2^2) (μ.prod ν) :=
    hbounded _ _ ((ha.comp measurable_fst).mul (hD.pow_const 2)) (B*C^2)
      (fun p=>by rw [abs_of_nonneg (mul_nonneg (ha0 p.1) (sq_nonneg _))]; exact
        mul_le_mul (haB p.1) (by rw [←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hDB p.1 p.2) 2) (sq_nonneg _) hB)
  have hQi : Integrable Q ν := hQprod.integral_prod_right
  have hQsum : ∫ j,Q j ∂ν≤A*R^2 := by
    unfold Q
    rw [←integral_integral_swap hQprod]
    have H := integral_mono hQprod.integral_prod_left (haI.const_mul (R^2)) (fun x=>by
      change (∫ y,a x*D x y^2 ∂ν)≤R^2*a x
      rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (hDR x) (ha0 x)).trans_eq (mul_comm _ _))
    rw [integral_const_mul] at H
    exact H.trans_eq (mul_comm _ _)
  change (∫ j,F j^2 ∂ν)≤_
  have H := integral_mono hFi (hQi.const_mul A) hCS
  rw [integral_const_mul] at H
  refine H.trans ((mul_le_mul_of_nonneg_left hQsum hA0).trans ?_)
  have hh := pow_le_pow_left₀ hA0 haL 2
  nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg R)]

end RieszChaos.ProofsB
