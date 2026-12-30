module

public import RieszChaos.ProofsB.Mid.MidChordBound
public import RieszChaos.ProofsB.Mid.MidProjectionGeneral

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- N7: integrating the outer centered force mark first costs its
uniform L² row κ, even when its source is the differentiated mark j.
No independence of the translated difference from the source is needed. -/
theorem mid_outer_force_row {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (D : X→Pos) (F : X→Y→Pos) (hD : Measurable D) (hF : Measurable (Function.uncurry F))
    {B C κ : ℝ} (hB : 0≤B) (hC : 0≤C) (hκ : 0≤κ)
    (hDb : ∀ x,‖D x‖≤B) (hFb : ∀ x y,‖F x y‖≤C)
    (hFr : ∀ x,∫ y,‖F x y‖^2 ∂ν≤κ^2) :
    ∫ q : X×Y,(inner ℝ (D q.1) (F q.1 q.2))^2 ∂(μ.prod ν) ≤
      κ^2*(∫ x,‖D x‖^2 ∂μ) := by
  have hbounded {Z : Type} [MeasurableSpace Z] (ρ : Measure Z) [IsProbabilityMeasure ρ]
      (f : Z→ℝ) (hf : Measurable f) (K : ℝ) (hb : ∀ z,|f z|≤K) : Integrable f ρ :=
    (integrable_const K).mono' hf.aestronglyMeasurable (ae_of_all _ fun z=>by simpa [Real.norm_eq_abs] using hb z)
  have hinner (x : X) (y : Y) : |inner ℝ (D x) (F x y)|≤B*C :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (hDb x) (hFb x y) (norm_nonneg _) hB)
  have hsq (x : X) (y : Y) : (inner ℝ (D x) (F x y))^2≤(B*C)^2 := by
    rw [←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hinner x y) 2
  have hm : Measurable (fun q : X×Y=>inner ℝ (D q.1) (F q.1 q.2)) :=
    (hD.comp measurable_fst).inner hF
  have hI := hbounded (μ.prod ν) _ (hm.pow_const 2) ((B*C)^2)
    (fun q=>by rw [abs_of_nonneg (sq_nonneg _)]; exact hsq q.1 q.2)
  rw [integral_prod _ hI]
  have hrow (x : X) : (∫ y,(inner ℝ (D x) (F x y))^2 ∂ν)≤κ^2*‖D x‖^2 := by
    have hm' : Measurable (fun y=>inner ℝ (D x) (F x y)) := hm.comp (measurable_const.prodMk measurable_id)
    have hI' := hbounded ν _ (hm'.pow_const 2) ((B*C)^2)
      (fun y=>by rw [abs_of_nonneg (sq_nonneg _)]; exact hsq x y)
    have hFI := hbounded ν _ (((hF.comp (measurable_const.prodMk measurable_id)).norm).pow_const 2) (C^2)
      (fun y=>by rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hFb x y) 2)
    have H := integral_mono hI' (hFI.const_mul (‖D x‖^2)) (fun y=>by
      rw [←sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (D x) (F x y)) 2).trans_eq (by change (‖D x‖ * ‖F x y‖)^2 = ‖D x‖^2 * ‖F x y‖^2; ring))
    rw [integral_const_mul] at H
    exact H.trans ((mul_le_mul_of_nonneg_left (hFr x) (sq_nonneg _)).trans_eq (mul_comm _ _))
  have hDI := hbounded μ _ (hD.norm.pow_const 2) (B^2)
    (fun x=>by rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hDb x) 2)
  exact (integral_mono hI.integral_prod_left (hDI.const_mul (κ^2)) hrow).trans_eq (integral_const_mul _ _)

end RieszChaos.ProofsB
