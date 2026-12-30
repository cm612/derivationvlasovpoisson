module

public import RieszChaos.ProofsB.ZeroSub.ZskOperator

/-! # Extending the propagator by identity outside the density subspace -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

variable {g : ℝ → Phase → ℝ} {b : ℝ}

noncomputable def zskExtendPropagator (hm : Measurable (g b)) (hn : ∀ z, 0 ≤ g b z)
    (U : Lp ℝ 2 (vlasovMeasure g b) →L[ℝ] Lp ℝ 2 (vlasovMeasure g b)) :
    Lp ℝ 2 (volume : Measure Phase) →L[ℝ] Lp ℝ 2 (volume : Measure Phase) :=
  1 + zskExtendOperator hm hn (U - 1)

theorem zsk_extendPropagator_apply (hm : Measurable (g b)) (hn : ∀ z, 0 ≤ g b z)
    (U : Lp ℝ 2 (vlasovMeasure g b) →L[ℝ] Lp ℝ 2 (vlasovMeasure g b))
    (v : Lp ℝ 2 (volume : Measure Phase)) :
    let J := (zskDensityEmbedding hm hn).toContinuousLinearMap
    zskExtendPropagator hm hn U v = v + J (U ((J†) v)) - J ((J†) v) := by
  let J := (zskDensityEmbedding hm hn).toContinuousLinearMap
  change v + J (U ((J†) v) - (J†) v) = v + J (U ((J†) v)) - J ((J†) v)
  rw [map_sub, add_sub_assoc]

theorem zsk_adjoint_extendPropagator_apply (hm : Measurable (g b)) (hn : ∀ z, 0 ≤ g b z)
    (U : Lp ℝ 2 (vlasovMeasure g b) →L[ℝ] Lp ℝ 2 (vlasovMeasure g b))
    (v : Lp ℝ 2 (volume : Measure Phase)) :
    let J := (zskDensityEmbedding hm hn).toContinuousLinearMap
    (J†) (zskExtendPropagator hm hn U v) = U ((J†) v) := by
  let J := (zskDensityEmbedding hm hn).toContinuousLinearMap
  have hJ (w : Lp ℝ 2 (vlasovMeasure g b)) : (J†) (J w) = w :=
    congrArg (fun A : Lp ℝ 2 (vlasovMeasure g b) →L[ℝ] Lp ℝ 2 (vlasovMeasure g b) => A w)
      (zskDensityEmbedding hm hn).adjoint_comp_self
  change (J†) (zskExtendPropagator hm hn U v) = U ((J†) v)
  rw [zsk_extendPropagator_apply, map_sub, map_add]
  change (J†) v + (J†) (J (U ((J†) v))) - (J†) (J ((J†) v)) = _
  rw [hJ, hJ]
  abel

theorem zsk_extend_propagator_integral_eq
    (hm : Measurable (g b)) (hn : ∀ z, 0 ≤ g b z) {I : Set ℝ}
    {K : ℝ → Phase → Phase → ℝ}
    {T : ℝ → (Lp ℝ 2 (vlasovMeasure g b) →L[ℝ] Lp ℝ 2 (vlasovMeasure g b))}
    {U : ℝ → ℝ → (Lp ℝ 2 (vlasovMeasure g b) →L[ℝ] Lp ℝ 2 (vlasovMeasure g b))}
    (hU : IsLinearisedPropagator I K T U) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    (v : Lp ℝ 2 (volume : Measure Phase)) :
    zskExtendPropagator hm hn (U t s) v = v -
      ∫ r in s..t, zskExtendOperator hm hn (T r) (zskExtendPropagator hm hn (U r s) v) := by
  let J := (zskDensityEmbedding hm hn).toContinuousLinearMap
  let w := (J†) v
  have hact (r : ℝ) : zskExtendOperator hm hn (T r) (zskExtendPropagator hm hn (U r s) v) =
      J (T r (U r s w)) := by
    change J (T r ((J†) (zskExtendPropagator hm hn (U r s) v))) = _
    rw [zsk_adjoint_extendPropagator_apply]
  simp_rw [hact]
  rw [J.intervalIntegral_comp_comm (hU.integrable s hs t ht w), zsk_extendPropagator_apply]
  change v + J (U t s w) - J w = _
  rw [hU.integral_eq s hs t ht w, map_sub]
  abel

#print axioms zskExtendPropagator
#print axioms zsk_extendPropagator_apply
#print axioms zsk_adjoint_extendPropagator_apply
#print axioms zsk_extend_propagator_integral_eq

end RieszChaos.ProofsB
