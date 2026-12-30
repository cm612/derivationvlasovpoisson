module
public import RieszChaos.ProofsB.Mid.MidQuadProjectionShapes
@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory
set_option backward.isDefEq.respectTransparency false
/-- Exact vanishing of all projected columns containing j when the
j-coordinate is centered. Fubini handles the listed order j,k. -/
theorem mid_j_zero_projections {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (V : X→X→X→X→ℝ)
    (hm : Measurable (fun q : X×X×X×X=>V q.1 q.2.1 q.2.2.1 q.2.2.2))
    {B : ℝ} (hB : 0≤B) (hVb : ∀ i j k m,|V i j k m|≤B)
    (hJ : ∀ i k m,∫ j,V i j k m ∂μ=0) :
    (∀ k m,∫ i,∫ j,V i j k m ∂μ ∂μ=0) ∧
    (∀ i m,∫ j,∫ k,V i j k m ∂μ ∂μ=0) ∧
    (∀ m,∫ i,∫ j,∫ k,V i j k m ∂μ ∂μ ∂μ=0) := by
  have hJK (i m : X) : ∫ j,∫ k,V i j k m ∂μ ∂μ=0 := by
    have hmap : Measurable (fun q : X×X=>(i,q.1,q.2,m)) :=
      measurable_const.prodMk (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
    have hM : Measurable (fun q : X×X=>V i q.1 q.2 m) := hm.comp hmap
    have hI : Integrable (fun q : X×X=>V i q.1 q.2 m) (μ.prod μ) := (integrable_const B).mono' hM.aestronglyMeasurable (ae_of_all _ fun q=>by rw [Real.norm_eq_abs]; exact hVb i q.1 q.2 m)
    rw [integral_integral_swap hI]
    simp_rw [hJ,integral_zero]
  refine ⟨fun k m=>by simp_rw [hJ,integral_zero],hJK,?_⟩
  intro m
  simp_rw [hJK,integral_zero]
end RieszChaos.ProofsB
