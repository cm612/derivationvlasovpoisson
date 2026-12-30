module

public import RieszChaos.ProofsB.ZeroSub.ZskPropagator
public import RieszChaos.Proofs.RegBackward2

/-! # The common-space propagator satisfies the full propagator interface -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos.Proofs

variable {g : ℝ → Phase → ℝ} {b : ℝ}

theorem zsk_extend_isPropagator (hm : Measurable (g b)) (hn : ∀ z, 0 ≤ g b z)
    {I : Set ℝ} {K : ℝ → Phase → Phase → ℝ}
    {T : ℝ → (Lp ℝ 2 (vlasovMeasure g b) →L[ℝ] Lp ℝ 2 (vlasovMeasure g b))}
    {U : ℝ → ℝ → (Lp ℝ 2 (vlasovMeasure g b) →L[ℝ] Lp ℝ 2 (vlasovMeasure g b))}
    (hU : IsLinearisedPropagator I K T U) :
    IsLinearisedPropagator (μ := volume) I (fun t z w => zsbLift (g b) (K t) (z,w))
      (fun t => zskExtendOperator hm hn (T t)) (fun t s => zskExtendPropagator hm hn (U t s)) := by
  let J := (zskDensityEmbedding hm hn).toContinuousLinearMap
  refine ⟨?_, ?_, ?_, ?_, fun t ht => zsk_extend_represents hm hn (hU.represents t ht)⟩
  · intro s hs
    simp [hU.identity s hs, zskExtendPropagator, zskExtendOperator]
  · intro t ht s hs r hr
    ext1 v
    change zskExtendPropagator hm hn (U t s) (zskExtendPropagator hm hn (U s r) v) =
      zskExtendPropagator hm hn (U t r) v
    rw [zsk_extendPropagator_apply, zsk_adjoint_extendPropagator_apply,
      zsk_extendPropagator_apply, zsk_extendPropagator_apply]
    have he (w : Lp ℝ 2 (vlasovMeasure g b)) : U t s (U s r w) = U t r w :=
      congrArg (fun A : Lp ℝ 2 (vlasovMeasure g b) →L[ℝ] Lp ℝ 2 (vlasovMeasure g b) => A w)
        (hU.composition t ht s hs r hr)
    change v + J (U s r ((J†) v)) - J ((J†) v) + J (U t s (U s r ((J†) v))) -
      J (U s r ((J†) v)) = v + J (U t r ((J†) v)) - J ((J†) v)
    rw [he]
    abel
  · exact fun s hs t ht v => zsk_extend_propagator_integral_eq hm hn hU hs ht v
  · intro s hs t ht v
    have he (r : ℝ) : zskExtendOperator hm hn (T r)
        (zskExtendPropagator hm hn (U r s) v) = J (T r (U r s ((J†) v))) := by
      change J (T r ((J†) (zskExtendPropagator hm hn (U r s) v))) = _
      rw [zsk_adjoint_extendPropagator_apply]
    simp_rw [he]
    have hint := hU.integrable s hs t ht ((J†) v)
    exact ⟨J.integrable_comp hint.1, J.integrable_comp hint.2⟩

theorem zsk_extendOperator_continuous (hm : Measurable (g b)) (hn : ∀ z, 0 ≤ g b z) :
    Continuous (zskExtendOperator hm hn) := by
  unfold zskExtendOperator
  fun_prop

#print axioms zsk_extend_isPropagator
#print axioms zsk_extendOperator_continuous

end RieszChaos.ProofsB
