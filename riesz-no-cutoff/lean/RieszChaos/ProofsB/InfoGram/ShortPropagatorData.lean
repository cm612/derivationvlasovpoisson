module

public import RieszChaos.ProofsB.InfoGram.ShortOperatorContinuity
public import RieszChaos.ProofsB.InfoGram.ShortFramePullback
public import RieszChaos.ProofsB.M3SoftCentring

/-! # Exact uncut propagator data on the physical observation interval -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory RieszChaos.Proofs
open scoped ENNReal NNReal

/-- The library interval parameter T−1 gives exactly the physical
strip [0,T]. No positive long-time path-loss profile is used. -/
theorem infoGram_short_propagator_data {T : ℝ} {f : ℝ→Phase→ℝ}
    {Φ : ℝ→ℝ→Phase→Phase} (hf : SoftProfileCoulomb T f) (H : SoftVlasovFrameFields T f Φ)
    (hT : 0<T) {F B : ℝ} (hF : 0≤F) (hB : 0≤B)
    (hρ : ∀ s∈softTimeInterval T,∀ x,|spatialDensity f s x|≤F)
    (hψ : ∀ s∈softTimeInterval T,∀ p,‖velocityScore f s p‖≤B) :
    ∃ D : LinearisedPropagatorData 2 (T-1) f, D.Φ=Φ := by
  letI := ecm1_isProbabilityMeasure_vlasovMeasure_zero hf hT
  obtain ⟨A,hA⟩ := ecm1_exists_pulledBackOperator hf H hT
  have hc := infoGram_short_operator_continuity hf H hT hF hB hρ hψ hA
  obtain ⟨U,hU⟩ := exists_isLinearisedPropagator_proof (a:=0) (b:=T) hA hc
  have he : profileTimeInterval (T-1) = softTimeInterval T := by
    unfold profileTimeInterval softTimeInterval
    rw [sub_add_cancel]
  have hframe : IsVlasovFrame 2 (T-1) f Φ := by
    refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
    · rw [he]; exact H.identity
    · rw [he]; exact H.composition
    · rw [he]; exact H.contDiffOn
    · rw [he]; exact H.contDiffOn_backward
    · rw [he]; exact H.deriv
    · rw [he]; exact H.pushes_measure
    · rw [he]; exact H.pushes_measure_backward
  have hc' : ContinuousOn A (profileTimeInterval (T-1)) := he ▸ hc
  have hU' : IsLinearisedPropagator (profileTimeInterval (T-1)) (pulledBackKernel 2 f Φ) A U :=
    he ▸ hU
  refine ⟨⟨Φ,A,U,hframe,hc',hU',?_,?_⟩,rfl⟩
  · intro t ht
    rw [he] at ht
    let e := infoGram_shortFrameEquiv H hT.le ht
    have hm : MeasurePreserving e (vlasovMeasure f 0) (vlasovMeasure f t) :=
      H.pushes_measure t ht
    have h := soft_linearisedKernel_separatelyCentred hf hT H ht
    constructor
    · intro z
      change (∫ p, (fun q=>linearisedKernel 2 f t (Φ t 0 z) q) (e p)
        ∂(vlasovMeasure f 0))=0
      exact (hm.integral_comp' _).trans (h.1 _)
    · intro z
      change (∫ p, (fun q=>linearisedKernel 2 f t q (Φ t 0 z)) (e p)
        ∂(vlasovMeasure f 0))=0
      exact (hm.integral_comp' _).trans (h.2 _)
  · intro t ht
    rw [he] at ht
    obtain ⟨C,hC,hrow,hcol⟩ := ecm1_pulled_bounds hf H hT ht
    refine ⟨pr_uncurry_comp_measurable (K:=linearisedKernel 2 f t)
      (ecm1_linK_measurable hf hT ht) (H.pushes_measure t ht).measurable,
      ⟨C.toNNReal,?_⟩,⟨C.toNNReal,?_⟩⟩
    · rw [ENNReal.coe_toNNReal hC.ne]
      exact Filter.Eventually.of_forall hrow
    · rw [ENNReal.coe_toNNReal hC.ne]
      exact Filter.Eventually.of_forall hcol

end RieszChaos.ProofsB
