module

public import RieszChaos.ProofsB.E3Grad.SG20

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

lemma hasFDerivAt_timeIntegrated_comp
    {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K Q : ℝ → Phase → Phase → ℝ} {CK CQ DK DQ : ℝ}
    (hCK0 : 0 ≤ CK) (hCQ0 : 0 ≤ CQ) (hDK0 : 0 ≤ DK) (hDQ0 : 0 ≤ DQ)
    (hKcont : Continuous (fun q : ℝ × (Phase × Phase) => K q.1 q.2.1 q.2.2))
    (hQcont : Continuous (fun q : ℝ × (Phase × Phase) => Q q.1 q.2.1 q.2.2))
    (hKdiff : ∀ u : ℝ, ContDiff ℝ 1 (fun p : Phase × Phase => K u p.1 p.2))
    (hQdiff : ∀ u : ℝ, ContDiff ℝ 1 (fun p : Phase × Phase => Q u p.1 p.2))
    (hKb : ∀ u z z', |K u z z'| ≤ CK)
    (hQb : ∀ u z z', |Q u z z'| ≤ CQ)
    (hKD : ∀ u (p : Phase × Phase),
      ‖fderiv ℝ (fun q : Phase × Phase => K u q.1 q.2) p‖ ≤ DK)
    (hQD : ∀ u (p : Phase × Phase),
      ‖fderiv ℝ (fun q : Phase × Phase => Q u q.1 q.2) p‖ ≤ DQ)
    {a0 b0 : ℝ} (hab : a0 ≤ b0) (z z' : Phase) :
    HasFDerivAt (fun x : Phase =>
      timeIntegratedKernel (compKernel μ K Q) a0 b0 x z')
      (∫ u in a0..b0,
        compDerivExpr μ K Q u z z') z := by
  have hcompcont : Continuous (fun q : ℝ × (Phase × Phase) =>
      compKernel μ K Q q.1 q.2.1 q.2.2) :=
    compKernel_continuous (μ := μ) hKcont hQcont hCK0 hCQ0 hKb hQb
  have hcont_slice : Continuous (fun p : ℝ × Phase =>
      compKernel μ K Q p.1 p.2 z') := by
    have hmap : Continuous (fun p : ℝ × Phase =>
        ((p.1, (p.2, z')) : ℝ × (Phase × Phase))) := by
      have h1 : Continuous (fun p : ℝ × Phase => p.1) := continuous_fst
      have h2 : Continuous (fun p : ℝ × Phase => p.2) := continuous_snd
      exact h1.prodMk (h2.prodMk continuous_const)
    exact hcompcont.comp hmap
  have hderiv_all : ∀ u ∈ Set.uIcc a0 b0, ∀ w : Phase,
      HasFDerivAt (fun x : Phase => compKernel μ K Q u x z')
        (fderiv ℝ (fun x : Phase => compKernel μ K Q u x z') w) w := by
    intro u hu w
    exact compKernel_hasFDerivAt_family (μ := μ) hCK0 hCQ0 hKdiff hQdiff
      hKb hQb hKD hQD u w z'
  have hbd : ∃ C : ℝ, ∀ u ∈ Set.uIcc a0 b0, ∀ w : Phase,
      ‖compDerivExpr μ K Q u w z'‖ ≤ C :=
    ⟨CQ * DK + CK * DQ, fun u _ w =>
      compDerivExpr_norm_le (μ := μ) hCK0 hCQ0 hDK0 hDQ0 hKdiff hQdiff
        hKb hQb hKD hQD u w z'⟩
  have hhas := hasFDerivAt_intervalIntegral_z'
    (h := fun u w => compKernel μ K Q u w z') (t₀ := a0) (t := b0)
    (z := z) (C := CQ * DK + CK * DQ) hcont_slice
    (fun u hu w =>
      compKernel_hasFDerivAt_family (μ := μ) hCK0 hCQ0 hKdiff hQdiff
        hKb hQb hKD hQD u w z')
    (fun u hu w => by
      rw [compKernel_fderiv_eq_compDerivExpr (μ := μ) hCK0 hCQ0 hKdiff hQdiff
        hKb hQb hKD hQD u w z']
      exact compDerivExpr_norm_le (μ := μ) hCK0 hCQ0 hDK0 hDQ0
        hKdiff hQdiff hKb hQb hKD hQD u w z')
  have hfun : (fun x : Phase =>
      timeIntegratedKernel (compKernel μ K Q) a0 b0 x z') =
      fun x : Phase => ∫ u in a0..b0, compKernel μ K Q u x z' := rfl
  rw [hfun]
  convert hhas using 1
  refine intervalIntegral.integral_congr fun u hu => ?_
  have huI : u ∈ Set.uIcc a0 b0 := hu
  rw [compKernel_fderiv_eq_compDerivExpr (μ := μ) hCK0 hCQ0 hKdiff hQdiff
    hKb hQb hKD hQD u z z']
