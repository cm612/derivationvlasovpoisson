module

public import RieszChaos.ProofsB.E3Grad.SG13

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

lemma gradL2_sq_eq_integral {μ : Measure Phase} [IsProbabilityMeasure μ]
    {Q : Phase → Phase → ℝ} {B : ℝ}
    (hmeas : AEStronglyMeasurable (fun p : Phase × Phase =>
      gradNormKernel Q p.1 p.2) (μ.prod μ))
    (hbd : ∀ p : Phase × Phase, gradNormKernel Q p.1 p.2 ≤ B) (hB0 : 0 ≤ B) :
    gradL2 μ Q ^ 2 =
      ∫ p : Phase × Phase, (gradNormKernel Q p.1 p.2) ^ 2 ∂(μ.prod μ) := by
  have hInt : Integrable (fun p : Phase × Phase =>
      (gradNormKernel Q p.1 p.2) ^ 2) (μ.prod μ) := by
    have hmeas2 : AEStronglyMeasurable (fun p : Phase × Phase =>
        (gradNormKernel Q p.1 p.2) ^ 2) (μ.prod μ) := by
      have h := hmeas.pow 2
      convert h using 1
    refine Integrable.of_bound hmeas2 (B ^ 2) ?_
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbd p) 2
  have hnonneg : 0 ≤ ∫ z : Phase, ∫ z' : Phase,
      (gradNormKernel Q z z') ^ 2 ∂μ ∂μ := by
    refine integral_nonneg fun z => integral_nonneg fun z' => ?_
    positivity
  unfold gradL2
  rw [Real.sq_sqrt hnonneg]
  exact (integral_prod (fun p : Phase × Phase =>
    (gradNormKernel Q p.1 p.2) ^ 2) hInt).symm

lemma lintegral_gradNorm_sq_le_of_gradL2_le {μ : Measure Phase} [IsProbabilityMeasure μ]
    {Q : Phase → Phase → ℝ} {H B : ℝ}
    (hmeas : AEStronglyMeasurable (fun p : Phase × Phase =>
      gradNormKernel Q p.1 p.2) (μ.prod μ))
    (hbd : ∀ p : Phase × Phase, gradNormKernel Q p.1 p.2 ≤ B) (hB0 : 0 ≤ B)
    (hH0 : 0 ≤ H) (hgrad : gradL2 μ Q ≤ H) :
    (∫⁻ p : Phase × Phase,
      ENNReal.ofReal ((gradNormKernel Q p.1 p.2) ^ 2) ∂(μ.prod μ)) ≤
      ENNReal.ofReal (H ^ 2) := by
  have hInt : Integrable (fun p : Phase × Phase =>
      (gradNormKernel Q p.1 p.2) ^ 2) (μ.prod μ) := by
    have hmeas2 : AEStronglyMeasurable (fun p : Phase × Phase =>
        (gradNormKernel Q p.1 p.2) ^ 2) (μ.prod μ) := by
      have h := hmeas.pow 2
      convert h using 1
    refine Integrable.of_bound hmeas2 (B ^ 2) ?_
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbd p) 2
  have hnonneg : 0 ≤ᵐ[μ.prod μ] fun p : Phase × Phase =>
      (gradNormKernel Q p.1 p.2) ^ 2 :=
    Filter.Eventually.of_forall fun p => sq_nonneg _
  have hlin : (∫⁻ p : Phase × Phase,
      ENNReal.ofReal ((gradNormKernel Q p.1 p.2) ^ 2) ∂(μ.prod μ)) =
      ENNReal.ofReal (∫ p : Phase × Phase,
        (gradNormKernel Q p.1 p.2) ^ 2 ∂(μ.prod μ)) :=
    (ofReal_integral_eq_lintegral_ofReal hInt hnonneg).symm
  rw [hlin, ← gradL2_sq_eq_integral hmeas hbd hB0]
  apply ENNReal.ofReal_le_ofReal
  have hsq : gradL2 μ Q ^ 2 ≤ H ^ 2 := by
    have hg0 : 0 ≤ gradL2 μ Q := Real.sqrt_nonneg _
    exact pow_le_pow_left₀ hg0 hgrad 2
  simpa [sq] using hsq

lemma gradL2_le_kernelHSNorm_of_gradNorm_le {μ : Measure Phase} [IsProbabilityMeasure μ]
    {Q K : Phase → Phase → ℝ}
    (hK : IsHilbertSchmidtKernel μ K) (hK0 : ∀ z z', 0 ≤ K z z')
    (hle : ∀ z z', gradNormKernel Q z z' ≤ K z z')
    (hQmeas : AEMeasurable (fun p : Phase × Phase =>
      (gradNormKernel Q p.1 p.2) ^ 2) (μ.prod μ)) :
    gradL2 μ Q ≤ kernelHSNorm μ K := by
  have hB0 : 0 ≤ kernelHSNorm μ K := kernelHSNorm_nonneg μ K
  have hKmeas : AEMeasurable (fun p : Phase × Phase => (K p.1 p.2) ^ 2) (μ.prod μ) := by
    have hm : AEStronglyMeasurable (fun p : Phase × Phase => (K p.1 p.2) ^ 2) (μ.prod μ) := by
      have h := hK.aestronglyMeasurable.pow 2
      convert h using 1
      funext p
      simp [Function.uncurry, Pi.pow_apply]
    exact hm.aemeasurable
  exact gradL2_le_of_gradNormKernel_le_lintegral (μ := μ) hB0 hQmeas (fun p => hle p.1 p.2) (fun p => hK0 p.1 p.2) hKmeas
    (lintegral_sq_le_of_kernelHSNorm_le hB0 hK le_rfl)

lemma compKernel_gradNorm_eq_family
    {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K Q : ℝ → Phase → Phase → ℝ} {CK CQ DK DQ : ℝ}
    (hCK0 : 0 ≤ CK) (hCQ0 : 0 ≤ CQ)
    (hKdiff : ∀ u : ℝ, ContDiff ℝ 1 (fun p : Phase × Phase => K u p.1 p.2))
    (hQdiff : ∀ u : ℝ, ContDiff ℝ 1 (fun p : Phase × Phase => Q u p.1 p.2))
    (hKb : ∀ u z z', |K u z z'| ≤ CK)
    (hQb : ∀ u z z', |Q u z z'| ≤ CQ)
    (hKD : ∀ u (p : Phase × Phase),
      ‖fderiv ℝ (fun q : Phase × Phase => K u q.1 q.2) p‖ ≤ DK)
    (hQD : ∀ u (p : Phase × Phase),
      ‖fderiv ℝ (fun q : Phase × Phase => Q u q.1 q.2) p‖ ≤ DQ)
    (u : ℝ) (z z' : Phase) :
    gradNormKernel (compKernel μ K Q u) z z' =
      ‖compDerivExpr μ K Q u z z'‖ := by
  have hKDex : ∃ D : ℝ, 0 ≤ D ∧ ∀ p : Phase × Phase,
      ‖fderiv ℝ (fun q : Phase × Phase => K u q.1 q.2) p‖ ≤ D :=
    ⟨DK, le_trans (norm_nonneg _) (hKD u (z, z')), hKD u⟩
  have hQDex : ∃ D : ℝ, 0 ≤ D ∧ ∀ p : Phase × Phase,
      ‖fderiv ℝ (fun q : Phase × Phase => Q u q.1 q.2) p‖ ≤ D :=
    ⟨DQ, le_trans (norm_nonneg _) (hQD u (z, z')), hQD u⟩
  have hfirst := compKernel_hasFDerivAt_first (μ := μ) hCK0 hCQ0 (hKdiff u) (hKb u)
    (hQdiff u) (hQb u) hKDex hQDex z z'
  have hcompfun : (fun z0 : Phase =>
      compKernel μ (fun _ => K u) (fun _ => Q u) 0 z0 z') =
      fun z0 : Phase => compKernel μ K Q u z0 z' := by
    funext z0
    rfl
  rw [hcompfun] at hfirst
  have hder : compDerivExpr μ (fun _ => K u) (fun _ => Q u) 0 z z' =
      compDerivExpr μ K Q u z z' := rfl
  unfold gradNormKernel
  rw [hfirst.fderiv, hder]
