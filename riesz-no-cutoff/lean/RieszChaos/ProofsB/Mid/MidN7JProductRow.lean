module
public import RieszChaos.ProofsB.Mid.MidOuterKernelJoint
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
/-- j-column conditional estimate with |A|, integrated over the
remaining impulse mark using its actual second row, not its
supremum. -/
theorem mid_N7_j_product_row {μ : Measure Phase} [IsProbabilityMeasure μ] {N : ℕ}
    (A : Phase→Phase→Pos) (V : Phase→Phase→Phase→Phase→ℝ)
    (hm : Measurable (fun q : Phase×Phase×Phase×Phase=>V q.1 q.2.1 q.2.2.1 q.2.2.2))
    {B R D : ℝ} (hB : 0≤B) (hR : 0≤R) (hD : 0≤D)
    (hVb : ∀ i j k m,|V i j k m|≤B)
    (hAI : ∀ i,Integrable (fun k=>‖A i k‖^2) μ)
    (hAr : ∀ i,∫ k,‖A i k‖^2 ∂μ≤R^2)
    (hJ : ∀ i k,∫ m,(∫ j,V i j k m ∂μ)^2 ∂μ≤(D*‖A i k‖/(N:ℝ))^2) :
    ∀ i,∫ q : Phase×Phase,(∫ j,V i j q.1 q.2 ∂μ)^2 ∂(μ.prod μ)≤(D*R/(N:ℝ))^2 := by
  intro i
  let W (q : Phase×Phase) := ∫ j,V i j q.1 q.2 ∂μ
  have hWm : Measurable W := by
    have hmap : Measurable (fun p : (Phase×Phase)×Phase=>(i,p.2,p.1.1,p.1.2)) :=
      measurable_const.prodMk (measurable_snd.prodMk (measurable_fst.fst.prodMk measurable_fst.snd))
    have hVm : Measurable (fun p : (Phase×Phase)×Phase=>V i p.2 p.1.1 p.1.2) := hm.comp hmap
    exact hVm.stronglyMeasurable.integral_prod_right'.measurable
  have hWb (q : Phase×Phase) : |W q|≤B := by
    have hmap : Measurable (fun j : Phase=>(i,j,q.1,q.2)) :=
      measurable_const.prodMk (measurable_id.prodMk measurable_const)
    have hVm : Measurable (fun j=>V i j q.1 q.2) := hm.comp hmap
    have hI : Integrable (fun j=>V i j q.1 q.2) μ := (integrable_const B).mono' hVm.aestronglyMeasurable
      (ae_of_all _ fun j=>by rw [Real.norm_eq_abs]; exact hVb _ _ _ _)
    exact abs_integral_le_integral_abs.trans ((integral_mono hI.abs (integrable_const _) (fun j=>hVb _ _ _ _)).trans_eq (by simp))
  have hWi : Integrable (fun q=>W q^2) (μ.prod μ) := (integrable_const (B^2)).mono' (hWm.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun q=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hWb q) 2)
  change (∫ q,W q^2 ∂(μ.prod μ))≤_
  rw [integral_prod _ hWi]
  have H := integral_mono hWi.integral_prod_left ((hAI i).const_mul ((D/(N:ℝ))^2)) (fun k=>(hJ i k).trans_eq (by ring))
  rw [integral_const_mul] at H
  exact H.trans ((mul_le_mul_of_nonneg_left (hAr i) (sq_nonneg _)).trans_eq (by ring))
end RieszChaos.ProofsB
