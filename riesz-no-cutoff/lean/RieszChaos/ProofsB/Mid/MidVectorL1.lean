module

public import RieszChaos.ProofsB.Mid.MidVectorMoment

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Finset
set_option backward.isDefEq.respectTransparency false

/-- L¹ conditional norm estimate derived from exact subset variance,
with |S| rather than total number of labels. -/
theorem mid_vector_subset_l1 {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {N : ℕ} (S : Finset (Fin N)) (A : X→Pos) (hm : Measurable A) {B R : ℝ}
    (hB : 0≤B) (hR : 0≤R) (hb : ∀ x,‖A x‖≤B) (hc : ∫ x,A x ∂μ=0)
    (hR' : ∫ x,‖A x‖^2 ∂μ≤R^2) :
    ∫ Z : Fin N→X,‖∑ k∈S,A (Z k)‖ ∂(Measure.pi fun _ : Fin N=>μ)≤Real.sqrt (S.card:ℝ)*R := by
  let ρ := Measure.pi fun _ : Fin N=>μ
  let G (Z : Fin N→X) := ‖∑ k∈S,A (Z k)‖
  have hGm : Measurable G := by
    unfold G
    exact (Finset.measurable_sum _ (fun k _=>hm.comp (measurable_pi_apply k))).norm
  have hGb (Z : Fin N→X) : G Z≤(S.card:ℝ)*B := by
    unfold G
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun k _=>hb (Z k))).trans_eq (by simp))
  have hGi : Integrable (fun Z=>G Z^2) ρ :=
    (integrable_const (((S.card:ℝ)*B)^2)).mono' (hGm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun Z=>by
        change ‖G Z^2‖≤((S.card:ℝ)*B)^2
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hGb Z) 2)
  have H := mid_vector_subset_moment (μ:=μ) S A hm hB hb hc
  have H' : (∫ Z,G Z^2 ∂ρ)≤(Real.sqrt (S.card:ℝ)*R)^2 := by
    change (∫ Z,‖∑ k∈S,A (Z k)‖^2 ∂ρ)≤_
    rw [H,mul_pow,Real.sq_sqrt (by positivity)]
    exact mul_le_mul_of_nonneg_left hR' (by positivity)
  have hs : Real.sqrt (∫ Z,G Z^2 ∂ρ)≤Real.sqrt (S.card:ℝ)*R :=
    (Real.sqrt_le_sqrt H').trans_eq (Real.sqrt_sq (by positivity))
  have H'' := mid_row_product_bound (μ:=ρ) G (fun _=>1) (fun _=>norm_nonneg _) (fun _=>zero_le_one)
    hGi (by simp) (show 0≤Real.sqrt (S.card:ℝ)*R by positivity) zero_le_one hs (by simp)
  simpa [G,ρ] using H''.2

end RieszChaos.ProofsB
