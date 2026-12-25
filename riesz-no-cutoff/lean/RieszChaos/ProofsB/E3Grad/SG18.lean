module

public import RieszChaos.ProofsB.E3Grad.SG17

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.E3

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.M6

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

lemma aemeasurable_of_sq {X : Type*} [MeasurableSpace X] {ρ : Measure X}
    {f : X → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hf : AEMeasurable (fun x => f x ^ 2) ρ) : AEMeasurable f ρ := by
  have h := hf.sqrt
  have hfun : (fun x => Real.sqrt (f x ^ 2)) = f := by
    funext x
    exact Real.sqrt_sq (hf0 x)
  rwa [hfun] at h

set_option maxHeartbeats 790000 in
lemma gradL2_sub_le_of_hasFDerivAt {μ : Measure Phase} [IsProbabilityMeasure μ]
    {Q1 Q2 Qsub : Phase → Phase → ℝ}
    (hsub : ∀ z z', Qsub z z' = Q1 z z' - Q2 z z')
    (h1 : ∀ z z', HasFDerivAt (fun w : Phase => Q1 w z')
      (fderiv ℝ (fun w : Phase => Q1 w z') z) z)
    (h2 : ∀ z z', HasFDerivAt (fun w : Phase => Q2 w z')
      (fderiv ℝ (fun w : Phase => Q2 w z') z) z)
    (hm1 : AEMeasurable (fun p : Phase × Phase =>
      (gradNormKernel Q1 p.1 p.2) ^ 2) (μ.prod μ))
    (hm2 : AEMeasurable (fun p : Phase × Phase =>
      (gradNormKernel Q2 p.1 p.2) ^ 2) (μ.prod μ))
    (hmsub : AEMeasurable (fun p : Phase × Phase =>
      (gradNormKernel Qsub p.1 p.2) ^ 2) (μ.prod μ))
    {B1 B2 : ℝ} (hB10 : 0 ≤ B1) (hB20 : 0 ≤ B2)
    (hb1 : ∀ p : Phase × Phase, gradNormKernel Q1 p.1 p.2 ≤ B1)
    (hb2 : ∀ p : Phase × Phase, gradNormKernel Q2 p.1 p.2 ≤ B2) :
    gradL2 μ Qsub ≤ gradL2 μ Q1 + gradL2 μ Q2 := by
  set ρ : Measure (Phase × Phase) := μ.prod μ with hρ
  let f1 : Phase × Phase → ℝ := fun p => gradNormKernel Q1 p.1 p.2
  let f2 : Phase × Phase → ℝ := fun p => gradNormKernel Q2 p.1 p.2
  have hf10 : ∀ p, 0 ≤ f1 p := fun p => norm_nonneg _
  have hf20 : ∀ p, 0 ≤ f2 p := fun p => norm_nonneg _
  have hm1' : AEMeasurable (fun p : Phase × Phase => (f1 p) ^ 2) ρ := hm1
  have hm2' : AEMeasurable (fun p : Phase × Phase => (f2 p) ^ 2) ρ := hm2
  have hf1meas : AEMeasurable f1 ρ := aemeasurable_of_sq hf10 hm1'
  have hf2meas : AEMeasurable f2 ρ := aemeasurable_of_sq hf20 hm2'
  have hL1 : (∫⁻ p : Phase × Phase, ENNReal.ofReal ((f1 p) ^ 2) ∂ρ) ≤
      ENNReal.ofReal ((gradL2 μ Q1) ^ 2) := by
    have hmeas : AEStronglyMeasurable (fun p : Phase × Phase =>
        gradNormKernel Q1 p.1 p.2) (μ.prod μ) := hf1meas.aestronglyMeasurable
    have h := lintegral_gradNorm_sq_le_of_gradL2_le (μ := μ) hmeas hb1 hB10
      (Real.sqrt_nonneg _) le_rfl
    simpa [f1, ρ, gradL2] using h
  have hL2 : (∫⁻ p : Phase × Phase, ENNReal.ofReal ((f2 p) ^ 2) ∂ρ) ≤
      ENNReal.ofReal ((gradL2 μ Q2) ^ 2) := by
    have hmeas : AEStronglyMeasurable (fun p : Phase × Phase =>
        gradNormKernel Q2 p.1 p.2) (μ.prod μ) := hf2meas.aestronglyMeasurable
    have h := lintegral_gradNorm_sq_le_of_gradL2_le (μ := μ) hmeas hb2 hB20
      (Real.sqrt_nonneg _) le_rfl
    simpa [f2, ρ, gradL2] using h
  have hA0 : 0 ≤ gradL2 μ Q1 := Real.sqrt_nonneg _
  have hB0 : 0 ≤ gradL2 μ Q2 := Real.sqrt_nonneg _
  have hadd_lin : (∫⁻ p : Phase × Phase,
      ENNReal.ofReal ((f1 p + f2 p) ^ 2) ∂ρ) ≤
      ENNReal.ofReal ((gradL2 μ Q1 + gradL2 μ Q2) ^ 2) :=
    lintegral_add_sq_le (μ := ρ) hf10 hf20 hf1meas hf2meas hA0 hB0 hL1 hL2
  -- pointwise bound for the difference derivative
  have hpt : ∀ p : Phase × Phase,
      gradNormKernel Qsub p.1 p.2 ≤ f1 p + f2 p := by
    intro p
    have h1p := h1 p.1 p.2
    have h2p := h2 p.1 p.2
    have hsub_fun : (fun w : Phase => Qsub w p.2) =
        (fun w : Phase => Q1 w p.2) - (fun w : Phase => Q2 w p.2) := by
      funext w
      exact hsub w p.2
    have hder_sub : HasFDerivAt (fun w : Phase => Qsub w p.2)
        (fderiv ℝ (fun w : Phase => Q1 w p.2) p.1 -
          fderiv ℝ (fun w : Phase => Q2 w p.2) p.1) p.1 := by
      rw [hsub_fun]
      exact h1p.sub h2p
    have hfd : fderiv ℝ (fun w : Phase => Qsub w p.2) p.1 =
        fderiv ℝ (fun w : Phase => Q1 w p.2) p.1 -
          fderiv ℝ (fun w : Phase => Q2 w p.2) p.1 := hder_sub.fderiv
    unfold gradNormKernel
    rw [hfd]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl le_rfl)
  have hGmeas : AEMeasurable (fun p : Phase × Phase => (f1 p + f2 p) ^ 2) ρ := by
    have hsum : AEMeasurable (fun p : Phase × Phase => f1 p + f2 p) ρ := hf1meas.add hf2meas
    have hmul := hsum.mul hsum
    convert hmul using 1
    funext p
    rw [Pi.mul_apply, pow_two]
  have hGmeas' : AEMeasurable (fun p : Phase × Phase => (f1 p + f2 p) ^ 2) (μ.prod μ) := by
    simpa [ρ] using hGmeas
  have hGlin : (∫⁻ p : Phase × Phase,
      ENNReal.ofReal ((f1 p + f2 p) ^ 2) ∂(μ.prod μ)) ≤
      ENNReal.ofReal ((gradL2 μ Q1 + gradL2 μ Q2) ^ 2) := by
    simpa [ρ] using hadd_lin
  have hmsub' : AEMeasurable (fun p : Phase × Phase =>
      (gradNormKernel Qsub p.1 p.2) ^ 2) (μ.prod μ) := hmsub
  exact gradL2_le_of_gradNormKernel_le_lintegral (μ := μ) (Q := Qsub)
    (G := fun p : Phase × Phase => f1 p + f2 p)
    (B := gradL2 μ Q1 + gradL2 μ Q2) (add_nonneg hA0 hB0)
    hmsub' (fun p => hpt p) (fun p => add_nonneg (hf10 p) (hf20 p)) hGmeas' hGlin
