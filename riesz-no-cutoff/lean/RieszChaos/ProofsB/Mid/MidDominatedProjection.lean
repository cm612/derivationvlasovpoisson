module

public import RieszChaos.ProofsB.Mid.MidWeightedProjection

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Set MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

/-- Weighted projection estimate for a signed increment dominated by a
nonnegative factorized envelope. Apply with either mark integrated and
the other held fixed. -/
theorem mid_dominated_projection_l2 {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (a : X→ℝ) (D V : X→Y→ℝ) (ha : Measurable a) (hD : Measurable (Function.uncurry D))
    (hV : Measurable (Function.uncurry V))
    {B C L R : ℝ} (hB : 0≤B) (hC : 0≤C) (hL : 0≤L) (hR : 0≤R)
    (ha0 : ∀ x,0≤a x) (haB : ∀ x,a x≤B)
    (hD0 : ∀ x j,0≤D x j) (hDB : ∀ x j,D x j≤C)
    (hVD : ∀ x j,|V x j|≤a x*D x j)
    (haL : ∫ x,a x ∂μ≤L) (hDR : ∀ x,∫ j,D x j^2 ∂ν≤R^2) :
    ∫ j,(∫ x,V x j ∂μ)^2 ∂ν≤(L*R)^2 := by
  have hb (x : X) (j : Y) : 0≤a x*D x j := mul_nonneg (ha0 _) (hD0 _ _)
  have hb' (x : X) (j : Y) : a x*D x j≤B*C := mul_le_mul (haB _) (hDB _ _) (hD0 _ _) hB
  have hbounded {Z : Type} [MeasurableSpace Z] (ρ : Measure Z) [IsProbabilityMeasure ρ]
      (g : Z→ℝ) (hg : Measurable g) (M : ℝ) (hgb : ∀ q,|g q|≤M) : Integrable g ρ :=
    (integrable_const M).mono' hg.aestronglyMeasurable (ae_of_all _ fun q=>by simpa [Real.norm_eq_abs] using hgb q)
  let F (j : Y) := ∫ x,a x*D x j ∂μ
  have hm : Measurable F := by
    have H : Measurable (fun q : Y×X=>a q.2*D q.2 q.1) :=
      (ha.comp measurable_snd).mul (hD.comp measurable_swap)
    exact (H.stronglyMeasurable.integral_prod_right' (ν:=μ)).measurable
  have hF0 (j : Y) : 0≤F j := integral_nonneg (fun x=>hb x j)
  have hFb (j : Y) : F j≤B*C := by
    have hI : Integrable (fun x=>a x*D x j) μ :=
      hbounded μ _ (ha.mul (hD.comp (measurable_id.prodMk measurable_const))) _
        (fun x=>by rw [abs_of_nonneg (hb x j)]; exact hb' x j)
    exact (integral_mono hI (integrable_const _) (fun x=>hb' x j)).trans_eq (by simp)
  have hrow (j : Y) : |∫ x,V x j ∂μ|≤F j := by
    have hI : Integrable (fun x=>a x*D x j) μ :=
      hbounded μ _ (ha.mul (hD.comp (measurable_id.prodMk measurable_const))) _
        (fun x=>by rw [abs_of_nonneg (hb x j)]; exact hb' x j)
    have hV' : Integrable (fun x=>V x j) μ :=
      hbounded μ _ (hV.comp (measurable_id.prodMk measurable_const)) _ (fun x=>(hVD x j).trans (hb' x j))
    exact abs_integral_le_integral_abs.trans (integral_mono hV'.abs hI (fun x=>hVD x j))
  have hFi : Integrable (fun j=>F j^2) ν :=
    hbounded ν _ (hm.pow_const 2) ((B*C)^2) (fun j=>by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hF0 j) (hFb j) 2)
  have h := integral_mono_of_nonneg (μ:=ν) (ae_of_all _ fun j=>sq_nonneg (∫ x,V x j ∂μ)) hFi
    (ae_of_all _ fun j=>by
      change (∫ x,V x j ∂μ)^2≤F j^2
      rw [←sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hrow j) 2)
  exact h.trans (mid_weighted_projection_l2 a D ha hD hB hC hL hR ha0 haB
    (fun x j=>by rw [abs_of_nonneg (hD0 x j)]; exact hDB x j) haL hDR)

end RieszChaos.ProofsB
