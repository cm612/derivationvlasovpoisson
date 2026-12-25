module

public import RieszChaos.ProofsB.E3Grad.SG16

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

lemma rowL2_measurable_param {μ : Measure Phase} [IsProbabilityMeasure μ]
    {Q : ℝ → Phase → Phase → ℝ}
    (hQcont : Continuous (fun q : ℝ × (Phase × Phase) => Q q.1 q.2.1 q.2.2))
    (z : Phase) :
    Measurable (fun t : ℝ => SoftGrad.rowL2 μ (Q t) z) := by
  let F : ℝ → Phase → ℝ := fun t z' => (Q t z z') ^ 2
  have hFcont : Continuous (Function.uncurry F) := by
    have hmap : Continuous (fun p : ℝ × Phase =>
        ((p.1, (z, p.2)) : ℝ × (Phase × Phase))) := by
      have h1 : Continuous (fun p : ℝ × Phase => p.1) := continuous_fst
      have h2 : Continuous (fun p : ℝ × Phase => p.2) := continuous_snd
      exact h1.prodMk (continuous_const.prodMk h2)
    have h := hQcont.comp hmap
    have hsq := h.pow 2
    change Continuous (fun p : ℝ × Phase => (Q p.1 z p.2) ^ 2)
    exact hsq
  have hIntSM : StronglyMeasurable (fun t : ℝ => ∫ z' : Phase, F t z' ∂μ) :=
    (hFcont.stronglyMeasurable).integral_prod_right (ν := μ)
  have hsqrt : Measurable (fun t : ℝ => Real.sqrt (∫ z' : Phase, F t z' ∂μ)) :=
    hIntSM.measurable.sqrt
  simpa [SoftGrad.rowL2, F] using hsqrt

lemma gradNormKernel_measurable_param
    {Q : ℝ → Phase → Phase → ℝ}
    (hQcont : Continuous (fun q : ℝ × (Phase × Phase) => Q q.1 q.2.1 q.2.2)) :
    Measurable (fun q : ℝ × (Phase × Phase) =>
      gradNormKernel (Q q.1) q.2.1 q.2.2) := by
  have h := continuous_partial_fst_measurable
    (F := fun q : ℝ × (Phase × Phase) => Q q.1 q.2.1 q.2.2) hQcont
  have hnorm := h.norm
  convert hnorm using 1
  funext q
  rfl

lemma gradL2_measurable_param {μ : Measure Phase} [IsProbabilityMeasure μ]
    {Q : ℝ → Phase → Phase → ℝ}
    (hQcont : Continuous (fun q : ℝ × (Phase × Phase) => Q q.1 q.2.1 q.2.2))
    (hQdiff : ∀ t : ℝ, ContDiff ℝ 1 (fun p : Phase × Phase => Q t p.1 p.2))
    {D : ℝ} (hD0 : 0 ≤ D)
    (hQD : ∀ t (p : Phase × Phase),
      ‖fderiv ℝ (fun q : Phase × Phase => Q t q.1 q.2) p‖ ≤ D) :
    Measurable (fun t : ℝ => gradL2 μ (Q t)) := by
  set ρ : Measure (Phase × Phase) := μ.prod μ with hρ
  let Gfun : ℝ × (Phase × Phase) → ℝ := fun q =>
    gradNormKernel (Q q.1) q.2.1 q.2.2
  have hGmeas : Measurable Gfun :=
    gradNormKernel_measurable_param hQcont
  have hG2meas : Measurable (fun q : ℝ × (Phase × Phase) => (Gfun q) ^ 2) := by
    have h := hGmeas.mul hGmeas
    convert h using 1
    funext q
    rw [Pi.mul_apply, pow_two]
  let F : ℝ × (Phase × Phase) → ℝ := fun q => (Gfun q) ^ 2
  have hFSM : StronglyMeasurable F := hG2meas.stronglyMeasurable
  have hIntSM : StronglyMeasurable (fun t : ℝ =>
      ∫ p : Phase × Phase, F (t, p) ∂ρ) :=
    hFSM.integral_prod_right' (ν := ρ)
  have hsqrt : Measurable (fun t : ℝ =>
      Real.sqrt (∫ p : Phase × Phase, F (t, p) ∂ρ)) :=
    hIntSM.measurable.sqrt
  have hfun : (fun t : ℝ => gradL2 μ (Q t)) =
      fun t : ℝ => Real.sqrt (∫ p : Phase × Phase, F (t, p) ∂ρ) := by
    funext t
    have hmeas : AEStronglyMeasurable (fun p : Phase × Phase =>
        gradNormKernel (Q t) p.1 p.2) ρ := by
      have hincl : Measurable (fun p : Phase × Phase => (t, p)) :=
        measurable_const.prodMk measurable_id
      have h := hGmeas.comp hincl
      have h' : AEStronglyMeasurable (fun p : Phase × Phase =>
          gradNormKernel (Q t) p.1 p.2) ρ := by
        convert h.aestronglyMeasurable using 1
        funext p
        rfl
      exact h'
    have hbd : ∀ p : Phase × Phase, gradNormKernel (Q t) p.1 p.2 ≤ D := by
      intro p
      have hfst : fderiv ℝ (fun w : Phase => Q t w p.2) p.1 =
          fstDeriv (Q t) p.1 p.2 :=
        fderiv_section_fst p.1 p.2 ((hQdiff t).differentiable one_ne_zero (p.1, p.2))
      unfold gradNormKernel
      rw [hfst]
      exact (fstDeriv_norm_le p.1 p.2).trans (hQD t (p.1, p.2))
    have hEq := gradL2_sq_eq_integral (μ := μ) (Q := Q t) hmeas hbd hD0
    calc gradL2 μ (Q t) = Real.sqrt (gradL2 μ (Q t) ^ 2) :=
          (Real.sqrt_sq (Real.sqrt_nonneg _)).symm
      _ = Real.sqrt (∫ p : Phase × Phase, F (t, p) ∂ρ) := by
          rw [hEq]
  rw [hfun]
  exact hsqrt

lemma gradL2_le_of_gradNorm_le_const {μ : Measure Phase} [IsProbabilityMeasure μ]
    {Q : Phase → Phase → ℝ} {D : ℝ} (hD0 : 0 ≤ D)
    (hmeas : AEMeasurable (fun p : Phase × Phase =>
      (gradNormKernel Q p.1 p.2) ^ 2) (μ.prod μ))
    (hbdd : ∀ z z', gradNormKernel Q z z' ≤ D) :
    gradL2 μ Q ≤ D := by
  have hlin : (∫⁻ p : Phase × Phase,
      ENNReal.ofReal ((gradNormKernel Q p.1 p.2) ^ 2) ∂(μ.prod μ)) ≤
      ENNReal.ofReal (D ^ 2) := by
    calc (∫⁻ p : Phase × Phase,
        ENNReal.ofReal ((gradNormKernel Q p.1 p.2) ^ 2) ∂(μ.prod μ))
        ≤ ∫⁻ p : Phase × Phase, ENNReal.ofReal (D ^ 2) ∂(μ.prod μ) := by
          refine lintegral_mono fun p => ENNReal.ofReal_le_ofReal ?_
          exact pow_le_pow_left₀ (norm_nonneg _) (hbdd p.1 p.2) 2
      _ = ENNReal.ofReal (D ^ 2) := by
          rw [lintegral_const]
          have hμ : (μ.prod μ) Set.univ = 1 := IsProbabilityMeasure.measure_univ
          rw [hμ, mul_one]
  exact gradL2_le_of_gradNormKernel_le_lintegral (μ := μ) (Q := Q)
    (G := fun p : Phase × Phase => gradNormKernel Q p.1 p.2) (B := D) hD0
    hmeas (fun p => le_rfl) (fun p => norm_nonneg _) hmeas hlin
