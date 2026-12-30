module

public import RieszChaos.ProofsB.ZeroSub.ZstReferenceGenerator
public import RieszChaos.ProofsB.ZeroSub.ZstReferencePropagator
public import RieszChaos.ProofsB.ZeroSub.ZsbReference
public import RieszChaos.ProofsB.ZeroSub.ZskRefOpBound

/-! # Limiting regularised reference data -/

@[expose] public section

open MeasureTheory Set Filter RieszChaos.Proofs
open scoped ENNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

theorem zst_reference_of_bound {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hf : FlatProfile α T f) (D : LinearisedData α T f)
    (hχ : SmoothCutoff χ) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ R : ℝ, 0 < R → ∀ t ∈ profileTimeInterval T,
      ∀ G : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0),
      RepresentsIntegralOperator (regularisedPulledBackKernel α χ R f D.Φ t) G → ‖G‖ ≤ M) :
    Nonempty (ZsbReference D χ) := by
  haveI := hf.isProbabilityMeasure_vlasovMeasure_zero
  have h0 := FlatM4.pr_zero_mem_interval hf
  have hT : 0 ≤ T+1 := (mem_Icc.mp h0).2
  have hex (R : ℝ) (hR : 0 < R) : ∃ Q : ZsbBackwardData D f χ R,
      (ContinuousOn Q.TR (profileTimeInterval T) ∧
          ∀ t ∈ profileTimeInterval T, ‖Q.TR t‖ ≤ M) ∧
      ∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T,
        Measurable (Function.uncurry (Q.P s t)) ∧
          IsHilbertSchmidtKernel (vlasovMeasure f 0) (Q.P s t) := by
    obtain ⟨L, hL, h⟩ := zst_reference_generator hα hf D hχ hR
    let G := fun t => zstKernelOperator (L t)
    have hG : ContinuousOn G (profileTimeInterval T) :=
      zstKernelOperator.continuous.comp_continuousOn hL
    have hr t ht := (h t ht).2
    obtain ⟨UR, hprop, hHS⟩ := zst_prop_of_kernel_path hT hL hr
    have hfix (s : ℝ) (hs : s ∈ profileTimeInterval T) (t : ℝ)
        (ht : t ∈ profileTimeInterval T) :
        FixesConstants (UR t s) ∧ FixesConstants ((UR t s)†) :=
      zst_prop_constants_all hprop hG (fun t ht => (h t ht).1)
        (fun t ht => zsc_reference_kernel_centred hα hf D hχ hR ht) hs ht
    obtain ⟨Q, hQ, _, hQhs⟩ := zst_backward_assemble D h0 hprop hfix hHS
    refine ⟨Q, ⟨?_, ?_⟩, hQhs⟩
    · rw [hQ]
      exact hG
    · intro t ht
      rw [hQ]
      exact hbound R hR t ht _ (h t ht).2
  choose Q hQ using hex
  exact ⟨⟨Q, M, hM, fun R hR => (hQ R hR).1, fun R hR => (hQ R hR).2⟩⟩

theorem zst_reference {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (ha : α < 2) (hf : FlatProfile α T f)
    (D : LinearisedData α T f) (hχ : SmoothCutoff χ) :
    Nonempty (ZsbReference D χ) := by
  obtain ⟨M, hM, hbound⟩ := zsk_ref_op_bound hα ha hf D hχ
  exact zst_reference_of_bound hα hf D hχ M hM hbound

#print axioms zst_reference_of_bound
#print axioms zst_reference

end RieszChaos.ProofsB
