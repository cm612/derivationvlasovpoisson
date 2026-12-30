module

public import RieszChaos.ProofsB.Dense.CutoffPulledSchur
public import RieszChaos.ProofsB.ECM1SoftOps

/-! # Instantaneous difference of the uncut and regularized short-frame operators -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory RieszChaos.Proofs
open scoped ENNReal NNReal

/-- The actual uncut and regularized generators differ in norm by the
Schur cost of the omitted Coulomb core, uniformly on the short strip. -/
theorem infoGram_short_operator_cutoff {T : ℝ} {f : ℝ→Phase→ℝ}
    {Φ : ℝ→ℝ→Phase→Phase} (hf : SoftProfileCoulomb T f) (H : SoftVlasovFrameFields T f Φ)
    (hT : 0<T) {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) {d F B t : ℝ} (hd : 0<d)
    (hF : 0≤F) (hB : 0≤B) (ht : t∈softTimeInterval T)
    (hρ : ∀ x, |spatialDensity f t x|≤F) (hψ : ∀ p,‖velocityScore f t p‖≤B)
    {A S : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)}
    (hA : RepresentsIntegralOperator (pulledBackKernel 2 f Φ t) A)
    (hS : RepresentsIntegralOperator (regularisedPulledBackKernel 2 χ d f Φ t) S) :
    ‖A-S‖≤2*B*F*tailBallR d := by
  letI := ecm1_isProbabilityMeasure_vlasovMeasure_zero hf hT
  letI := ecm1_isProbabilityMeasure_vlasovMeasure H
    (ecm1_isProbabilityMeasure_vlasovMeasure_zero hf hT) ht
  have H' : IsSoftVlasovFrameOn T f Φ :=
    ⟨H.identity,H.composition,H.contDiffOn,H.contDiffOn_backward,H.deriv,H.pushes_measure,H.pushes_measure_backward⟩
  obtain ⟨hM,hrow,hcol⟩ := dense_cutoff_pulled_schur hf H' hχ ht hd hF hB hρ hψ
  obtain ⟨CR,hCR,hrowA,hcolA⟩ := ecm1_pulled_bounds hf H hT ht
  obtain ⟨CS,hCS,hSbd⟩ := ecm1_regPulled_bound hf H hT hχ hd
  have hAS : Measurable (Function.uncurry (pulledBackKernel 2 f Φ t)) :=
    pr_uncurry_comp_measurable (K:=linearisedKernel 2 f t) (ecm1_linK_measurable hf hT ht) (H.pushes_measure t ht).measurable
  have hintA := pr_schur_integrable_ae (μ:=vlasovMeasure f 0) hAS (Cr:=CR.toNNReal) (Cc:=CR.toNNReal)
    (Filter.Eventually.of_forall fun p=>by rw [ENNReal.coe_toNNReal hCR.ne]; exact hrowA p)
    (Filter.Eventually.of_forall fun p=>by rw [ENNReal.coe_toNNReal hCR.ne]; exact hcolA p)
  have hBound (p q : Phase) : ‖regularisedPulledBackKernel 2 χ d f Φ t p q‖≤CS := by
    rw [Real.norm_eq_abs]
    exact hSbd t ht p q
  have hintS := pr_schur_integrable_ae (μ:=vlasovMeasure f 0)
    (ecm1_reg_pulled_measurable hf H hT hχ hd ht) (Cr:=CS.toNNReal) (Cc:=CS.toNNReal)
    (Filter.Eventually.of_forall fun p=>pr_bounded_row hBound p)
    (Filter.Eventually.of_forall fun p=>pr_bounded_col hBound p)
  have hr := pr_represent_sub hA hS hintA hintS
  let C := 2*B*F*tailBallR d
  have hC : 0≤C := by dsimp [C]; positivity [tailBallR_nonneg d]
  have e (x : ℝ) : ‖x‖ₑ = ENNReal.ofReal |x| := Real.eNorm_eq_ofReal_abs x
  have Hnorm := pr_norm_of_rep hM hr hC hC
    (Filter.Eventually.of_forall fun p=>by simp_rw [e]; exact hrow p)
    (Filter.Eventually.of_forall fun p=>by simp_rw [e]; exact hcol p)
  rw [← pow_two,Real.sqrt_sq hC] at Hnorm
  exact Hnorm

end RieszChaos.ProofsB
