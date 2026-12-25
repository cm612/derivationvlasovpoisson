module

public import RieszChaos.ProofsB.E3Grad.SG19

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

lemma row_integral_shift_eq (g : ℝ → ℝ) (r Tau : ℝ) :
    (∫ u in r..Tau, g (Tau - u)) = ∫ v in (0 : ℝ)..(Tau - r), g v := by
  have h := intervalIntegral.integral_comp_sub_left g Tau (a := r) (b := Tau)
  have hlow : Tau - Tau = (0 : ℝ) := by ring
  simpa [hlow] using h

lemma rowSupL2_measurable_param {μ : Measure Phase} [IsProbabilityMeasure μ]
    {Q : ℝ → Phase → Phase → ℝ}
    (hQcont : Continuous (fun q : ℝ × (Phase × Phase) => Q q.1 q.2.1 q.2.2)) :
    Measurable (fun t : ℝ => rowSupL2 μ (Q t)) := by
  have hrow : ∀ n : ℕ, Measurable (fun t : ℝ =>
      SoftGrad.rowL2 μ (Q t) (TopologicalSpace.denseSeq Phase n)) :=
    fun n => rowL2_measurable_param (μ := μ) hQcont _
  have hmain := Measurable.sSup (s := (Set.univ : Set ℕ))
    (f := fun (n : ℕ) (t : ℝ) => SoftGrad.rowL2 μ (Q t) (TopologicalSpace.denseSeq Phase n))
    Set.countable_univ (fun n _ => hrow n)
  have hfun : (fun t : ℝ => sSup ((fun n => SoftGrad.rowL2 μ (Q t)
      (TopologicalSpace.denseSeq Phase n)) '' (Set.univ : Set ℕ))) =
      fun t : ℝ => rowSupL2 μ (Q t) := by
    funext t
    simp [rowSupL2, SoftGrad.rowSupD, Set.range]
  rwa [hfun] at hmain

lemma gradNorm_sq_aemeasurable_of_contDiff {μ : Measure Phase}
    {Q : Phase → Phase → ℝ}
    (hQ : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2)) :
    AEMeasurable (fun p : Phase × Phase => (gradNormKernel Q p.1 p.2) ^ 2)
      (μ.prod μ) := by
  have hcont_fd : Continuous (fun p : Phase × Phase =>
      fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) p) :=
    hQ.continuous_fderiv one_ne_zero
  have hfst_cont : Continuous (fun p : Phase × Phase =>
      fstDeriv Q p.1 p.2) := by
    unfold fstDeriv
    have hmap : Continuous (fun p : Phase × Phase => (p.1, p.2)) := continuous_id
    exact (hcont_fd.comp hmap).clm_comp continuous_const
  have hnorm_cont : Continuous (fun p : Phase × Phase =>
      ‖fstDeriv Q p.1 p.2‖) := hfst_cont.norm
  have hmeas : Measurable (fun p : Phase × Phase =>
      (gradNormKernel Q p.1 p.2) ^ 2) := by
    have h1 : Measurable (fun p : Phase × Phase => ‖fstDeriv Q p.1 p.2‖) :=
      hnorm_cont.measurable
    have h2 := h1.mul h1
    convert h2 using 1
    funext p
    rw [Pi.mul_apply, pow_two]
    unfold gradNormKernel
    rw [fderiv_section_fst p.1 p.2 ((hQ.differentiable one_ne_zero) (p.1, p.2))]
  exact hmeas.aemeasurable

lemma gradNorm_sq_aemeasurable_of_fderiv_stronglyMeasurable {μ : Measure Phase}
    {Q : Phase → Phase → ℝ}
    (hsm : StronglyMeasurable (fun p : Phase × Phase =>
      fderiv ℝ (fun w : Phase => Q w p.2) p.1)) :
    AEMeasurable (fun p : Phase × Phase => (gradNormKernel Q p.1 p.2) ^ 2)
      (μ.prod μ) := by
  have hnorm : StronglyMeasurable (fun p : Phase × Phase =>
      ‖fderiv ℝ (fun w : Phase => Q w p.2) p.1‖) := hsm.norm
  have hsq : StronglyMeasurable (fun p : Phase × Phase =>
      ‖fderiv ℝ (fun w : Phase => Q w p.2) p.1‖ ^ 2) := hnorm.pow 2
  have hfun : (fun p : Phase × Phase =>
      ‖fderiv ℝ (fun w : Phase => Q w p.2) p.1‖ ^ 2) =
      fun p : Phase × Phase => (gradNormKernel Q p.1 p.2) ^ 2 := by
    funext p
    rfl
  rw [hfun] at hsq
  exact hsq.aestronglyMeasurable.aemeasurable

lemma gradL2_le_of_gradNorm_bound_const {μ : Measure Phase} [IsProbabilityMeasure μ]
    {Q : Phase → Phase → ℝ} {D : ℝ} (hD0 : 0 ≤ D)
    (hmeas : AEMeasurable (fun p : Phase × Phase =>
      (gradNormKernel Q p.1 p.2) ^ 2) (μ.prod μ))
    (hbdd : ∀ z z', gradNormKernel Q z z' ≤ D) :
    gradL2 μ Q ≤ D :=
  gradL2_le_of_gradNorm_le_const hD0 hmeas hbdd
