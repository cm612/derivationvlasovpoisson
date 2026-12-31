module

public import RieszChaos.ProofsB.ZeroSub.ZskPropagator

/-! # Gram operators under the common-space extension -/

@[expose] public section

open MeasureTheory
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

variable {g : ℝ → Phase → ℝ} {b : ℝ}

theorem zsk_extendPropagator_adjoint (hm : Measurable (g b)) (hn : ∀ z, 0 ≤ g b z)
    (U : Lp ℝ 2 (vlasovMeasure g b) →L[ℝ] Lp ℝ 2 (vlasovMeasure g b)) :
    (zskExtendPropagator hm hn U)† = zskExtendPropagator hm hn (U†) := by
  simp [zskExtendPropagator, zskExtendOperator, map_add, map_sub,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]

/-- Extending the backward Gram defect by zero is the same as forming the
Gram defect of the propagator that is extended by identity. -/
theorem zsk_extend_gram_defect (hm : Measurable (g b)) (hn : ∀ z, 0 ≤ g b z)
    (U : Lp ℝ 2 (vlasovMeasure g b) →L[ℝ] Lp ℝ 2 (vlasovMeasure g b)) :
    1 - (zskExtendPropagator hm hn U)† ∘L (zskExtendPropagator hm hn U) =
      zskExtendOperator hm hn (1 - U† ∘L U) := by
  let J := (zskDensityEmbedding hm hn).toContinuousLinearMap
  rw [zsk_extendPropagator_adjoint]
  ext1 v
  change v - zskExtendPropagator hm hn (U†) (zskExtendPropagator hm hn U v) =
    J ((J†) v - (U†) (U ((J†) v)))
  rw [zsk_extendPropagator_apply, zsk_adjoint_extendPropagator_apply,
    zsk_extendPropagator_apply, map_sub]
  abel

#print axioms zsk_extendPropagator_adjoint
#print axioms zsk_extend_gram_defect

end RieszChaos.ProofsB
