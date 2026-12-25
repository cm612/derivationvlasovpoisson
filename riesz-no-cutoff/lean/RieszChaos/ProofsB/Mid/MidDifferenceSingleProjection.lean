module

public import RieszChaos.ProofsB.Mid.MidDominatedProjection
public import RieszChaos.ProofsB.Mid.MidProjectionNorm

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- The two single projections of the translated difference:
integrate the marked pair's first absolute product row, then take
the j second norm. Both signs and all translations are allowed.
Here a carries the exact 1/N and D carries the chord M2 row. -/
theorem mid_difference_single_projection {μ : Measure Phase} [IsProbabilityMeasure μ]
    (a : Phase→Phase→ℝ) (D V : Phase→Phase→Phase→ℝ)
    (ha : Measurable (Function.uncurry a))
    (hD : Measurable (fun q : Phase×Phase×Phase=>D q.1 q.2.1 q.2.2))
    (hV : Measurable (fun q : Phase×Phase×Phase=>V q.1 q.2.1 q.2.2))
    {A C R M : ℝ} (hA : 0≤A) (hC : 0≤C) (hR : 0≤R) (hM : 0≤M)
    (ha0 : ∀ i k,0≤a i k) (haB : ∀ i k,a i k≤A)
    (hD0 : ∀ i j k,0≤D i j k) (hDB : ∀ i j k,D i j k≤C)
    (hVD : ∀ i j k,|V i j k|≤a i k*D i j k)
    (haI : ∀ k,∫ i,a i k ∂μ≤R) (haK : ∀ i,∫ k,a i k ∂μ≤R)
    (hDR : ∀ i k,∫ j,D i j k^2 ∂μ≤M^2) :
    (∫ q : Phase×Phase,midProjI μ V q.1 q.2^2 ∂(μ.prod μ))≤(R*M)^2 ∧
    (∫ q : Phase×Phase,midProjK μ V q.1 q.2^2 ∂(μ.prod μ))≤(R*M)^2 := by
  have hi (k : Phase) : (∫ j,midProjI μ V j k^2 ∂μ)≤(R*M)^2 := by
    have hmap : Measurable (fun q : Phase×Phase=>(q.1,q.2,k)) := measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
    exact mid_dominated_projection_l2 (fun i=>a i k) (fun i j=>D i j k) (fun i j=>V i j k)
      (ha.comp (measurable_id.prodMk measurable_const)) (hD.comp hmap) (hV.comp hmap) hA hC hR hM
      (fun i=>ha0 i k) (fun i=>haB i k) (fun i j=>hD0 i j k) (fun i j=>hDB i j k)
      (fun i j=>hVD i j k) (haI k) (fun i=>hDR i k)
  have hk (i : Phase) : (∫ j,midProjK μ V i j^2 ∂μ)≤(R*M)^2 := by
    have hmap : Measurable (fun q : Phase×Phase=>(i,q.2,q.1)) := measurable_const.prodMk measurable_swap
    exact mid_dominated_projection_l2 (fun k=>a i k) (fun k j=>D i j k) (fun k j=>V i j k)
      (ha.comp (measurable_const.prodMk measurable_id)) (hD.comp hmap) (hV.comp hmap) hA hC hR hM
      (fun k=>ha0 i k) (fun k=>haB i k) (fun k j=>hD0 i j k) (fun k j=>hDB i j k)
      (fun k j=>hVD i j k) (haK i) (fun k=>hDR i k)
  have hv (i j k : Phase) : |V i j k|≤A*C := (hVD i j k).trans (mul_le_mul (haB i k) (hDB i j k) (hD0 i j k) hA)
  have hbounded {X : Type} [MeasurableSpace X] (ρ : Measure X) [IsProbabilityMeasure ρ]
      (F : X→ℝ) (hm : Measurable F) (B : ℝ) (hb : ∀ x,|F x|≤B) : Integrable F ρ :=
    (integrable_const B).mono' hm.aestronglyMeasurable (ae_of_all _ fun x=>by simpa [Real.norm_eq_abs] using hb x)
  have hmI : Measurable (fun q : Phase×Phase=>midProjI μ V q.1 q.2) := by
    have hmap : Measurable (fun q : (Phase×Phase)×Phase=>(q.2,q.1)) := measurable_swap
    exact (hV.comp hmap).stronglyMeasurable.integral_prod_right'.measurable
  have hmK : Measurable (fun q : Phase×Phase=>midProjK μ V q.1 q.2) := by
    have hmap : Measurable (fun q : (Phase×Phase)×Phase=>(q.1.1,q.1.2,q.2)) :=
      measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
    exact (hV.comp hmap).stronglyMeasurable.integral_prod_right'.measurable
  have hIb (j k : Phase) : |midProjI μ V j k|≤A*C := by
    have hI := hbounded μ (fun i=>V i j k) (hV.comp (measurable_id.prodMk (measurable_const (a:=(j,k))))) _ (fun i=>hv i j k)
    exact abs_integral_le_integral_abs.trans ((integral_mono hI.abs (integrable_const _) (fun i=>hv i j k)).trans_eq (by simp))
  have hKb (i j : Phase) : |midProjK μ V i j|≤A*C := by
    have hI := hbounded μ (fun k=>V i j k) (hV.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))) _ (fun k=>hv i j k)
    exact abs_integral_le_integral_abs.trans ((integral_mono hI.abs (integrable_const _) (fun k=>hv i j k)).trans_eq (by simp))
  have hI2 := hbounded (μ.prod μ) (fun q : Phase×Phase=>midProjI μ V q.1 q.2^2) (hmI.pow_const 2) ((A*C)^2)
    (fun q=>by rw [abs_of_nonneg (sq_nonneg _),←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hIb q.1 q.2) 2)
  have hK2 := hbounded (μ.prod μ) (fun q : Phase×Phase=>midProjK μ V q.1 q.2^2) (hmK.pow_const 2) ((A*C)^2)
    (fun q=>by rw [abs_of_nonneg (sq_nonneg _),←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hKb q.1 q.2) 2)
  constructor
  · rw [integral_prod_symm _ hI2]
    exact (integral_mono hI2.integral_prod_right (integrable_const _) hi).trans_eq (by simp)
  · rw [integral_prod _ hK2]
    exact (integral_mono hK2.integral_prod_left (integrable_const _) hk).trans_eq (by simp)

end RieszChaos.ProofsB
