module

public import RieszChaos.ProofsB.E3Grad.SG11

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

noncomputable def compDerivExpr (μ : Measure Phase)
    (K Q : ℝ → Phase → Phase → ℝ) (u : ℝ) (z z' : Phase) : Phase →L[ℝ] ℝ :=
  (∫ w : Phase, (Q u w z') • fderiv ℝ (fun x : Phase => K u w x) z ∂μ) +
    (∫ w : Phase, (K u w z') • fderiv ℝ (fun x : Phase => Q u x w) z ∂μ)

lemma compDerivExpr_stronglyMeasurable
    {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K Q : ℝ → Phase → Phase → ℝ}
    (hKcont : Continuous (fun q : ℝ × (Phase × Phase) => K q.1 q.2.1 q.2.2))
    (hQcont : Continuous (fun q : ℝ × (Phase × Phase) => Q q.1 q.2.1 q.2.2)) :
    StronglyMeasurable (fun q : ℝ × (Phase × Phase) =>
      compDerivExpr μ K Q q.1 q.2.1 q.2.2) := by
  simpa [compDerivExpr] using compKernel_fderiv_stronglyMeasurable (μ := μ) hKcont hQcont

lemma compKernel_hasFDerivAt_first
    {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K Q : Phase → Phase → ℝ} {CK B : ℝ}
    (hCK0 : 0 ≤ CK) (hB0 : 0 ≤ B)
    (hKdiff : ContDiff ℝ 1 (fun p : Phase × Phase => K p.1 p.2))
    (hKbd : ∀ z z' : Phase, |K z z'| ≤ CK)
    (hQdiff : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2))
    (hQbd : ∀ z z' : Phase, |Q z z'| ≤ B)
    (hKD : ∃ D : ℝ, 0 ≤ D ∧ ∀ p : Phase × Phase,
      ‖fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) p‖ ≤ D)
    (hQD : ∃ D : ℝ, 0 ≤ D ∧ ∀ p : Phase × Phase,
      ‖fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) p‖ ≤ D)
    (z z' : Phase) :
    HasFDerivAt (fun z0 : Phase =>
      compKernel μ (fun _ => K) (fun _ => Q) 0 z0 z')
      (compDerivExpr μ (fun _ => K) (fun _ => Q) 0 z z') z := by
  have hcontQ : Continuous (fun p : Phase × Phase => Q p.1 p.2) := hQdiff.continuous
  have hcontK : Continuous (fun p : Phase × Phase => K p.1 p.2) := hKdiff.continuous
  have hsec : ∀ w : Phase,
      fderiv ℝ (fun x : Phase => K w x) z = secDeriv K w z := by
    intro w
    exact fderiv_section_snd w z ((hKdiff.differentiable one_ne_zero) (w, z))
  have hfst : ∀ w : Phase,
      fderiv ℝ (fun x : Phase => Q x w) z = fstDeriv Q z w := by
    intro w
    exact fderiv_section_fst z w ((hQdiff.differentiable one_ne_zero) (z, w))
  have h1 := adjComp_hasFDerivAt_first (μ := μ) hCK0 hB0 hKdiff hKbd hcontQ hQbd
    hKD z z'
  have h2 := rightComp_hasFDerivAt_first (μ := μ) hCK0 hB0 hcontK hKbd hQdiff hQbd
    hQD z z'
  have hsum := h1.add h2
  have hcomp_eq : (fun z0 : Phase =>
      compKernel μ (fun _ => K) (fun _ => Q) 0 z0 z') =
      fun z0 : Phase =>
        (∫ w : Phase, K w z0 * Q w z' ∂μ) +
        (∫ w : Phase, Q z0 w * K w z' ∂μ) := by
    funext z0
    rfl
  have hder_eq : (∫ w : Phase, (Q w z') • secDeriv K w z ∂μ) +
      (∫ w : Phase, (K w z') • fstDeriv Q z w ∂μ) =
      compDerivExpr μ (fun _ => K) (fun _ => Q) 0 z z' := by
    dsimp [compDerivExpr]
    congr 1
    · refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      dsimp only
      rw [hsec w]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      dsimp only
      rw [hfst w]
  rw [hcomp_eq, ← hder_eq]
  exact hsum

lemma compKernel_gradNorm_eq
    {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K Q : Phase → Phase → ℝ} {CK B : ℝ}
    (hCK0 : 0 ≤ CK) (hB0 : 0 ≤ B)
    (hKdiff : ContDiff ℝ 1 (fun p : Phase × Phase => K p.1 p.2))
    (hKbd : ∀ z z' : Phase, |K z z'| ≤ CK)
    (hQdiff : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2))
    (hQbd : ∀ z z' : Phase, |Q z z'| ≤ B)
    (hKD : ∃ D : ℝ, 0 ≤ D ∧ ∀ p : Phase × Phase,
      ‖fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) p‖ ≤ D)
    (hQD : ∃ D : ℝ, 0 ≤ D ∧ ∀ p : Phase × Phase,
      ‖fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) p‖ ≤ D)
    (z z' : Phase) :
    gradNormKernel (compKernel μ (fun _ => K) (fun _ => Q) 0) z z' =
      ‖compDerivExpr μ (fun _ => K) (fun _ => Q) 0 z z'‖ := by
  unfold gradNormKernel
  rw [(compKernel_hasFDerivAt_first (μ := μ) hCK0 hB0 hKdiff hKbd hQdiff hQbd
    hKD hQD z z').fderiv]
