module

public import RieszChaos.ProofsB.E3Grad.SG10
public import RieszChaos.ProofsB.E3.CompKernelFacts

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

noncomputable def compKernel (μ : Measure Phase)
    (K Q : ℝ → Phase → Phase → ℝ) (u : ℝ) (z z' : Phase) : ℝ :=
  (∫ w : Phase, K u w z * Q u w z' ∂μ) +
    (∫ w : Phase, Q u z w * K u w z' ∂μ)

lemma compKernel_eq_adj_add_right (μ : Measure Phase)
    (K Q : ℝ → Phase → Phase → ℝ) (u : ℝ) (z z' : Phase) :
    compKernel μ K Q u z z' =
      SoftGrad.adjCompKernel μ (fun _ w x => K u w x) (fun _ w x => Q u w x) u z z' +
      SoftGrad.rightCompKernel μ (fun _ w x => K u w x) (fun _ w x => Q u w x) u z z' := by
  rfl

set_option maxHeartbeats 790000 in
lemma compKernel_fderiv_stronglyMeasurable
    {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K Q : ℝ → Phase → Phase → ℝ}
    (hKcont : Continuous (fun q : ℝ × (Phase × Phase) => K q.1 q.2.1 q.2.2))
    (hQcont : Continuous (fun q : ℝ × (Phase × Phase) => Q q.1 q.2.1 q.2.2)) :
    StronglyMeasurable (fun q : ℝ × (Phase × Phase) =>
      (∫ w : Phase, (Q q.1 w q.2.2) •
        fderiv ℝ (fun x : Phase => K q.1 w x) q.2.1 ∂μ) +
      (∫ w : Phase, (K q.1 w q.2.2) •
        fderiv ℝ (fun x : Phase => Q q.1 x w) q.2.1 ∂μ)) := by
  let secK : ℝ × (Phase × Phase) → (Phase →L[ℝ] ℝ) := fun r =>
    fderiv ℝ (fun x : Phase => K r.1 r.2.1 x) r.2.2
  let fstQ : ℝ × (Phase × Phase) → (Phase →L[ℝ] ℝ) := fun r =>
    fderiv ℝ (fun x : Phase => Q r.1 x r.2.2) r.2.1
  have hsecK : Measurable secK :=
    continuous_partial_snd_measurable (F := fun r : ℝ × (Phase × Phase) =>
      K r.1 r.2.1 r.2.2) hKcont
  have hfstQ : Measurable fstQ :=
    continuous_partial_fst_measurable (F := fun r : ℝ × (Phase × Phase) =>
      Q r.1 r.2.1 r.2.2) hQcont
  -- integrand 1 on ((ℝ × (Phase × Phase)) × Phase)
  let g1 : (ℝ × (Phase × Phase)) × Phase → (Phase →L[ℝ] ℝ) := fun r =>
    (Q r.1.1 r.2 r.1.2.2) • (secK (r.1.1, (r.2, r.1.2.1)))
  have hg1 : Measurable g1 := by
    have hsc : Measurable (fun r : (ℝ × (Phase × Phase)) × Phase =>
        Q r.1.1 r.2 r.1.2.2) := by
      have hmap : Measurable (fun r : (ℝ × (Phase × Phase)) × Phase =>
          ((r.1.1, (r.2, r.1.2.2)) : ℝ × (Phase × Phase))) := by
        have h1 : Measurable (fun r : (ℝ × (Phase × Phase)) × Phase => r.1.1) :=
          measurable_fst.comp measurable_fst
        have h2 : Measurable (fun r : (ℝ × (Phase × Phase)) × Phase => r.2) :=
          measurable_snd
        have h3 : Measurable (fun r : (ℝ × (Phase × Phase)) × Phase => r.1.2.2) :=
          (measurable_snd.comp measurable_snd).comp measurable_fst
        exact h1.prodMk (h2.prodMk h3)
      exact hQcont.measurable.comp hmap
    have hclm : Measurable (fun r : (ℝ × (Phase × Phase)) × Phase =>
        secK (r.1.1, (r.2, r.1.2.1))) := by
      have hmap : Measurable (fun r : (ℝ × (Phase × Phase)) × Phase =>
          ((r.1.1, (r.2, r.1.2.1)) : ℝ × (Phase × Phase))) := by
        have h1 : Measurable (fun r : (ℝ × (Phase × Phase)) × Phase => r.1.1) :=
          measurable_fst.comp measurable_fst
        have h2 : Measurable (fun r : (ℝ × (Phase × Phase)) × Phase => r.2) :=
          measurable_snd
        have h3 : Measurable (fun r : (ℝ × (Phase × Phase)) × Phase => r.1.2.1) :=
          (measurable_fst.comp measurable_snd).comp measurable_fst
        exact h1.prodMk (h2.prodMk h3)
      exact hsecK.comp hmap
    exact hsc.smul hclm
  -- integrand 2
  let g2 : (ℝ × (Phase × Phase)) × Phase → (Phase →L[ℝ] ℝ) := fun r =>
    (K r.1.1 r.2 r.1.2.2) • (fstQ (r.1.1, (r.1.2.1, r.2)))
  have hg2 : Measurable g2 := by
    have hsc : Measurable (fun r : (ℝ × (Phase × Phase)) × Phase =>
        K r.1.1 r.2 r.1.2.2) := by
      have hmap : Measurable (fun r : (ℝ × (Phase × Phase)) × Phase =>
          ((r.1.1, (r.2, r.1.2.2)) : ℝ × (Phase × Phase))) := by
        have h1 : Measurable (fun r : (ℝ × (Phase × Phase)) × Phase => r.1.1) :=
          measurable_fst.comp measurable_fst
        have h2 : Measurable (fun r : (ℝ × (Phase × Phase)) × Phase => r.2) :=
          measurable_snd
        have h3 : Measurable (fun r : (ℝ × (Phase × Phase)) × Phase => r.1.2.2) :=
          (measurable_snd.comp measurable_snd).comp measurable_fst
        exact h1.prodMk (h2.prodMk h3)
      exact hKcont.measurable.comp hmap
    have hclm : Measurable (fun r : (ℝ × (Phase × Phase)) × Phase =>
        fstQ (r.1.1, (r.1.2.1, r.2))) := by
      have hmap : Measurable (fun r : (ℝ × (Phase × Phase)) × Phase =>
          ((r.1.1, (r.1.2.1, r.2)) : ℝ × (Phase × Phase))) := by
        have h1 : Measurable (fun r : (ℝ × (Phase × Phase)) × Phase => r.1.1) :=
          measurable_fst.comp measurable_fst
        have h2 : Measurable (fun r : (ℝ × (Phase × Phase)) × Phase => r.1.2.1) :=
          (measurable_fst.comp measurable_snd).comp measurable_fst
        have h3 : Measurable (fun r : (ℝ × (Phase × Phase)) × Phase => r.2) :=
          measurable_snd
        exact h1.prodMk (h2.prodMk h3)
      exact hfstQ.comp hmap
    exact hsc.smul hclm
  have hI1 : StronglyMeasurable (fun q : ℝ × (Phase × Phase) =>
      ∫ w : Phase, (Q q.1 w q.2.2) •
        fderiv ℝ (fun x : Phase => K q.1 w x) q.2.1 ∂μ) := by
    have h := (hg1.stronglyMeasurable).integral_prod_right' (ν := μ)
    convert h using 1
  have hI2 : StronglyMeasurable (fun q : ℝ × (Phase × Phase) =>
      ∫ w : Phase, (K q.1 w q.2.2) •
        fderiv ℝ (fun x : Phase => Q q.1 x w) q.2.1 ∂μ) := by
    have h := (hg2.stronglyMeasurable).integral_prod_right' (ν := μ)
    convert h using 1
  exact hI1.add hI2
