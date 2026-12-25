module
public import RieszChaos.ProofsB.Mid.MidVectorL1
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Finset
set_option backward.isDefEq.respectTransparency false

/-- The centered vector sum bound on any finite index type, in
particular the complement of frozen marks. -/
theorem mid_vector_fintype_l1 {X I : Type} [MeasurableSpace X] [Fintype I]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (A : X→Pos) (hm : Measurable A) {B R : ℝ}
    (hB : 0≤B) (hR : 0≤R) (hb : ∀ x,‖A x‖≤B) (hc : ∫ x,A x ∂μ=0)
    (hR' : ∫ x,‖A x‖^2 ∂μ≤R^2) :
    ∫ Z : I→X,‖∑ k,A (Z k)‖ ∂(Measure.pi fun _ : I=>μ)≤Real.sqrt (Fintype.card I:ℝ)*R := by
  classical
  let e := (Fintype.equivFin I).symm
  have hmp := measurePreserving_piCongrLeft (fun _ : I=>μ) e
  have H := hmp.integral_comp' (fun Z : I→X=>‖∑ k,A (Z k)‖)
  rw [←H]
  have he (Z : Fin (Fintype.card I)→X) :
      (∑ k : I,A ((MeasurableEquiv.piCongrLeft (fun _ : I=>X) e) Z k))=∑ k : Fin (Fintype.card I),A (Z k) := by
    rw [← e.sum_comp (fun k=>A ((MeasurableEquiv.piCongrLeft (fun _ : I=>X) e) Z k))]
    simp only [MeasurableEquiv.piCongrLeft_apply_apply]
  simp_rw [he]
  simpa using mid_vector_subset_l1 (μ:=μ) (N:=Fintype.card I) Finset.univ A hm hB hR hb hc hR'
end RieszChaos.ProofsB
