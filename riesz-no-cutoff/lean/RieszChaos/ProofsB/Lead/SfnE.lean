module

public import RieszChaos.ProofsB.Lead.SfnD
public import RieszChaos.ProofsB.ECM1KernelBounds

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-- Uniform `S_4` bound for every operator representing the regularised pulled-back kernel. -/
theorem sfn_S4_of_rep {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hfr : IsSoftVlasovFrameOn T0 f Φ)
    [IsProbabilityMeasure (vlasovMeasure f 0)] :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ R : ℝ, 0 < R → ∀ t ∈ softTimeInterval T0,
      ∀ T : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0),
        RepresentsIntegralOperator (regularisedPulledBackKernel 2 χ R f Φ t) T →
        ∃ h : IsSchatten4 T, schatten4Norm T h ≤ S := by
  obtain ⟨B, CE, hB0, hCE0, hL⟩ := sfn_regLin_bound hf hT0 hχ
  obtain ⟨F, hF0, hcap⟩ := sfn_density_cap hf
  obtain ⟨CR, hCR0, hrc⟩ := M6.m4_Kx_rowcol hf hΦ hT0 hχ
  set C : ℝ := (B * (1 + CE)) ^ 2 * (F * (72 * Real.pi) + 2 * (F * (4 * Real.pi) + 1) + 1)
    with hCdef
  have hC0 : 0 ≤ C := by
    rw [hCdef]; positivity
  refine ⟨Real.sqrt (Real.sqrt (2 * C ^ 2 * (F * (4 * Real.pi) + 2))), Real.sqrt_nonneg _,
    fun R hR t ht T hT => ?_⟩
  have hμ0 : IsProbabilityMeasure (vlasovMeasure f 0) := inferInstance
  have hμt : IsProbabilityMeasure (vlasovMeasure f t) :=
    ecm1_isProbabilityMeasure_vlasovMeasure hΦ hμ0 ht
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, hT0.le⟩
  -- endpoint Hilbert--Schmidt bound at time `t`
  obtain ⟨hHS, hHSb⟩ := infoGram_short_s4_endpoint hf ht hF0 hC0 (hcap t ht)
  -- physical composition at time `t` for the regularised kernel
  have hcomp_t := sfn_comp_generic hf ht hF0 hCE0 hB0 (hcap t ht)
    (regularisedLinearisedKernel 2 χ R f t) (hL R hR t ht)
  -- measure-preserving characteristic and its measurable embedding
  have hmp : MeasurePreserving (Φ t 0) (vlasovMeasure f 0) (vlasovMeasure f t) :=
    hfr.pushes_measure t ht
  have hmpb : MeasurePreserving (Φ 0 t) (vlasovMeasure f t) (vlasovMeasure f 0) :=
    hfr.pushes_measure_backward t ht
  have hleft : Function.LeftInverse (Φ 0 t) (Φ t 0) := fun z => by
    have hc := hfr.composition 0 h0 t ht 0 h0 z
    rw [hfr.identity 0 h0 z] at hc
    exact hc
  have hright : ∀ y : Phase, Φ t 0 (Φ 0 t y) = y := fun y => by
    rw [hfr.composition t ht 0 h0 t ht y, hfr.identity t ht y]
  have hrange : Set.range (Φ t 0) = Set.univ :=
    Set.eq_univ_of_forall fun y => ⟨Φ 0 t y, hright y⟩
  have hemb : MeasurableEmbedding (Φ t 0) :=
    MeasurableEmbedding.of_measurable_inverse hmp.measurable
      (by rw [hrange]; exact MeasurableSet.univ) hmpb.measurable hleft
  have hmp2 : MeasurePreserving (Prod.map (Φ t 0) (Φ t 0))
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0))
      ((vlasovMeasure f t).prod (vlasovMeasure f t)) :=
    hmp.prod hmp
  have emb2 : MeasurableEmbedding (Prod.map (Φ t 0) (Φ t 0)) :=
    MeasurableEmbedding.prodMap hemb hemb
  -- Hilbert--Schmidt property and norm of the pulled-back majorant
  have hA_HS : IsHilbertSchmidtKernel (vlasovMeasure f 0)
      (schatten4EndpointMajorant Φ t C) := by
    have hm : MemLp (Function.uncurry (schatten4PhysMajorant C)) 2
        ((vlasovMeasure f t).prod (vlasovMeasure f t)) := hHS
    have heq : Function.uncurry (schatten4EndpointMajorant Φ t C) =
        Function.uncurry (schatten4PhysMajorant C) ∘ Prod.map (Φ t 0) (Φ t 0) := by
      funext p; rfl
    unfold IsHilbertSchmidtKernel
    rw [heq]
    exact hm.comp_measurePreserving hmp2
  have hA_norm : kernelHSNorm (vlasovMeasure f 0) (schatten4EndpointMajorant Φ t C) ≤
      Real.sqrt (2 * C ^ 2 * (F * (4 * Real.pi) + 2)) := by
    have hsq : kernelHSNormSq (vlasovMeasure f 0) (schatten4EndpointMajorant Φ t C) =
        kernelHSNormSq (vlasovMeasure f t) (schatten4PhysMajorant C) := by
      unfold kernelHSNormSq
      have hcomp := hmp2.integral_comp emb2
        (fun p : Phase × Phase => (schatten4PhysMajorant C p.1 p.2) ^ 2)
      simpa [schatten4EndpointMajorant, Function.comp_def, Prod.map] using hcomp
    unfold kernelHSNorm
    rw [hsq]
    exact hHSb
  -- Schur data for the regularised kernel on the initial frame
  have hKm := ecm1_reg_pulled_measurable hf hΦ hT0 hχ hR ht
  obtain ⟨CRt, hrow, hcol⟩ : ∃ CRt : ℝ≥0, (∀ z : Phase,
        ∫⁻ z', ‖regularisedPulledBackKernel 2 χ R f Φ t z z'‖ₑ ∂(vlasovMeasure f 0) ≤
          (CRt : ℝ≥0∞)) ∧ (∀ z' : Phase,
        ∫⁻ z, ‖regularisedPulledBackKernel 2 χ R f Φ t z z'‖ₑ ∂(vlasovMeasure f 0) ≤
          (CRt : ℝ≥0∞)) := by
    obtain ⟨hr, hc⟩ := (hrc R hR t ht)
    exact ⟨CR.toNNReal, fun z => hr z, fun z' => hc z'⟩
  have hK : Schatten4SchurData (vlasovMeasure f 0)
      (regularisedPulledBackKernel 2 χ R f Φ t) :=
    ⟨hKm, ⟨CRt, Filter.Eventually.of_forall hrow⟩, ⟨CRt, Filter.Eventually.of_forall hcol⟩⟩
  -- composition bound on the initial frame
  have hcompae : ∀ᵐ p ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)),
      (∫⁻ w, ‖regularisedPulledBackKernel 2 χ R f Φ t w p.1 *
          regularisedPulledBackKernel 2 χ R f Φ t w p.2‖ₑ ∂(vlasovMeasure f 0)) ≤
        ENNReal.ofReal (schatten4EndpointMajorant Φ t C p.1 p.2) := by
    have htr := hmp2.quasiMeasurePreserving.ae hcomp_t
    filter_upwards [htr] with p hp
    calc (∫⁻ w, ‖regularisedPulledBackKernel 2 χ R f Φ t w p.1 *
          regularisedPulledBackKernel 2 χ R f Φ t w p.2‖ₑ ∂(vlasovMeasure f 0))
        = ∫⁻ w, ‖regularisedLinearisedKernel 2 χ R f t (Φ t 0 w) (Φ t 0 p.1) *
            regularisedLinearisedKernel 2 χ R f t (Φ t 0 w) (Φ t 0 p.2)‖ₑ
              ∂(vlasovMeasure f 0) := rfl
      _ = ∫⁻ y, ‖regularisedLinearisedKernel 2 χ R f t y (Φ t 0 p.1) *
            regularisedLinearisedKernel 2 χ R f t y (Φ t 0 p.2)‖ₑ
              ∂(vlasovMeasure f t) :=
          hmp.lintegral_comp_emb hemb
            (fun y => ‖regularisedLinearisedKernel 2 χ R f t y (Φ t 0 p.1) *
              regularisedLinearisedKernel 2 χ R f t y (Φ t 0 p.2)‖ₑ)
      _ ≤ ENNReal.ofReal (schatten4PhysMajorant C (Φ t 0 p.1) (Φ t 0 p.2)) := hp
      _ = ENNReal.ofReal (schatten4EndpointMajorant Φ t C p.1 p.2) := rfl
  have hAB : Schatten4CompBound (vlasovMeasure f 0)
      (regularisedPulledBackKernel 2 χ R f Φ t) (schatten4EndpointMajorant Φ t C) :=
    ⟨hA_HS, Filter.Eventually.of_forall fun p =>
        schatten4PhysMajorant_nonneg hC0 _ _, hcompae⟩
  obtain ⟨hT4, hsq⟩ := isSchatten4_of_compBound hK hAB hT
  refine ⟨hT4, ?_⟩
  have h2 := hsq hT4
  have hx0 : 0 ≤ schatten4Norm T hT4 := schatten4Norm_nonneg _ _
  have hbound : schatten4Norm T hT4 ^ 2 ≤
      Real.sqrt (2 * C ^ 2 * (F * (4 * Real.pi) + 2)) :=
    h2.trans hA_norm
  calc schatten4Norm T hT4
      = Real.sqrt (schatten4Norm T hT4 ^ 2) := (Real.sqrt_sq hx0).symm
    _ ≤ Real.sqrt (Real.sqrt (2 * C ^ 2 * (F * (4 * Real.pi) + 2))) :=
        Real.sqrt_le_sqrt hbound

end RieszChaos.ProofsB
