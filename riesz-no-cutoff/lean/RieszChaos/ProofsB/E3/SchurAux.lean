module

public import RieszChaos.ProofsB.E3.Defs
public import RieszChaos.ProofsB.E3.RowComp
public import RieszChaos.ProofsB.ECM1GradAux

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

/-- Local fast instances for `Phase = Pos × Pos` product typeclasses (the
generic product search loops on the fourfold product `Phase × Phase` in this
environment). -/
instance instContinuousSMulPhase : ContinuousSMul ℝ Phase := inferInstance
instance instContinuousSMulPhaseProd : ContinuousSMul ℝ (Phase × Phase) :=
  Prod.continuousSMul (M := ℝ) (X := Phase) (Y := Phase)

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

/-- Second-slot partial derivative of a binary kernel, as a CLM in the
first phase variable. -/
noncomputable def secDeriv (K : Phase → Phase → ℝ) (w z : Phase) : Phase →L[ℝ] ℝ :=
  (fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) (w, z)).comp
    (ContinuousLinearMap.inr ℝ Phase Phase)

/-- First-slot partial derivative of a binary kernel, as a CLM in the
first phase variable. -/
noncomputable def fstDeriv (Q : Phase → Phase → ℝ) (z w : Phase) : Phase →L[ℝ] ℝ :=
  (fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) (z, w)).comp
    (ContinuousLinearMap.inl ℝ Phase Phase)

lemma hasFDerivAt_section_snd {K : Phase → Phase → ℝ} (w x : Phase)
    (hK : DifferentiableAt ℝ (fun q : Phase × Phase => K q.1 q.2) (w, x)) :
    HasFDerivAt (fun u : Phase => K w u) (secDeriv K w x) x := by
  have hmap : HasFDerivAt (fun u : Phase => ((w, u) : Phase × Phase))
      (ContinuousLinearMap.inr ℝ Phase Phase) x := by
    have h1 : HasFDerivAt (fun u : Phase => ((w, u) : Phase × Phase))
        ((0 : Phase →L[ℝ] Phase).prod (ContinuousLinearMap.id ℝ Phase)) x :=
      (hasFDerivAt_const (𝕜 := ℝ) w x).prodMk (hasFDerivAt_id (𝕜 := ℝ) (x := x))
    simpa [ContinuousLinearMap.inr] using h1
  exact hK.hasFDerivAt.comp x hmap

lemma fderiv_section_snd {K : Phase → Phase → ℝ} (w x : Phase)
    (hK : DifferentiableAt ℝ (fun q : Phase × Phase => K q.1 q.2) (w, x)) :
    fderiv ℝ (fun u : Phase => K w u) x = secDeriv K w x :=
  (hasFDerivAt_section_snd w x hK).fderiv

lemma hasFDerivAt_section_fst {Q : Phase → Phase → ℝ} (x w : Phase)
    (hQ : DifferentiableAt ℝ (fun q : Phase × Phase => Q q.1 q.2) (x, w)) :
    HasFDerivAt (fun u : Phase => Q u w) (fstDeriv Q x w) x := by
  have hmap : HasFDerivAt (fun u : Phase => ((u, w) : Phase × Phase))
      (ContinuousLinearMap.inl ℝ Phase Phase) x := by
    have h1 : HasFDerivAt (fun u : Phase => ((u, w) : Phase × Phase))
        ((ContinuousLinearMap.id ℝ Phase).prod (0 : Phase →L[ℝ] Phase)) x :=
      (hasFDerivAt_id (𝕜 := ℝ) (x := x)).prodMk (hasFDerivAt_const (𝕜 := ℝ) w x)
    simpa [ContinuousLinearMap.inl] using h1
  exact hQ.hasFDerivAt.comp x hmap

lemma fderiv_section_fst {Q : Phase → Phase → ℝ} (x w : Phase)
    (hQ : DifferentiableAt ℝ (fun q : Phase × Phase => Q q.1 q.2) (x, w)) :
    fderiv ℝ (fun u : Phase => Q u w) x = fstDeriv Q x w :=
  (hasFDerivAt_section_fst x w hQ).fderiv

lemma secDeriv_norm_le {K : Phase → Phase → ℝ} (w z : Phase) :
    ‖secDeriv K w z‖ ≤ ‖fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) (w, z)‖ := by
  unfold secDeriv
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have hinr : ‖ContinuousLinearMap.inr ℝ Phase Phase‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
    simp [ContinuousLinearMap.inr]
  calc ‖fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) (w, z)‖ *
        ‖ContinuousLinearMap.inr ℝ Phase Phase‖
      ≤ ‖fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) (w, z)‖ * 1 :=
        mul_le_mul_of_nonneg_left hinr (norm_nonneg _)
    _ = ‖fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) (w, z)‖ := mul_one _

lemma fstDeriv_norm_le {Q : Phase → Phase → ℝ} (z w : Phase) :
    ‖fstDeriv Q z w‖ ≤ ‖fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) (z, w)‖ := by
  unfold fstDeriv
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have hinl : ‖ContinuousLinearMap.inl ℝ Phase Phase‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
    simp [ContinuousLinearMap.inl]
  calc ‖fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) (z, w)‖ *
        ‖ContinuousLinearMap.inl ℝ Phase Phase‖
      ≤ ‖fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) (z, w)‖ * 1 :=
        mul_le_mul_of_nonneg_left hinl (norm_nonneg _)
    _ = ‖fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) (z, w)‖ := mul_one _

/-- Differentiability in the first variable of the `T_v^* Q` composition
kernel. -/
lemma adjComp_hasFDerivAt_first
    {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K Q : Phase → Phase → ℝ} {CK B : ℝ}
    (hCK0 : 0 ≤ CK) (hB0 : 0 ≤ B)
    (hKdiff : ContDiff ℝ 1 (fun p : Phase × Phase => K p.1 p.2))
    (hKbd : ∀ z z' : Phase, |K z z'| ≤ CK)
    (hQcont : Continuous (fun p : Phase × Phase => Q p.1 p.2))
    (hQbd : ∀ z z' : Phase, |Q z z'| ≤ B)
    (hKD : ∃ D : ℝ, 0 ≤ D ∧ ∀ p : Phase × Phase,
      ‖fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) p‖ ≤ D)
    (z z' : Phase) :
    HasFDerivAt (fun z0 : Phase => ∫ w : Phase, K w z0 * Q w z' ∂μ)
      (∫ w : Phase, (Q w z') • secDeriv K w z ∂μ) z := by
  obtain ⟨D, hD0, hD⟩ := hKD
  let F : Phase → Phase → ℝ := fun z0 w => K w z0 * Q w z'
  let F' : Phase → Phase → Phase →L[ℝ] ℝ := fun z0 w => (Q w z') • secDeriv K w z0
  have hKcont : Continuous (fun p : Phase × Phase => K p.1 p.2) := hKdiff.continuous
  have hFcont : ∀ z0 : Phase, Continuous (fun w : Phase => K w z0 * Q w z') := by
    intro z0
    have h1 : Continuous (fun w : Phase => K w z0) :=
      hKcont.comp (continuous_id.prodMk continuous_const)
    have h2 : Continuous (fun w : Phase => Q w z') :=
      hQcont.comp (continuous_id.prodMk continuous_const)
    exact h1.mul h2
  have hF'cont : ∀ z0 : Phase, Continuous (fun w : Phase => (Q w z') • secDeriv K w z0) := by
    intro z0
    have hKf : Continuous (fun p : Phase × Phase =>
        fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) p) :=
      hKdiff.continuous_fderiv one_ne_zero
    have hsec : Continuous (fun w : Phase => secDeriv K w z0) := by
      unfold secDeriv
      have hmap : Continuous (fun w : Phase => ((w, z0) : Phase × Phase)) :=
        continuous_id.prodMk continuous_const
      exact (hKf.comp hmap).clm_comp continuous_const
    have hQw : Continuous (fun w : Phase => Q w z') :=
      hQcont.comp (continuous_id.prodMk continuous_const)
    exact hQw.smul hsec
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := μ) (𝕜 := ℝ) (E := ℝ) (H := Phase) (α := Phase)
    (F := F) (F' := F') (bound := fun _ => B * D)
    (s := (univ : Set Phase)) (x₀ := z) Filter.univ_mem ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards with x
    exact (hFcont x).aestronglyMeasurable
  · refine Integrable.of_bound (hFcont z).aestronglyMeasurable (CK * B) ?_
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hKbd w z) (hQbd w z') (abs_nonneg _) hCK0
  · exact (hF'cont z).aestronglyMeasurable
  · filter_upwards with w
    intro x _
    show ‖(Q w z') • secDeriv K w x‖ ≤ B * D
    rw [norm_smul, Real.norm_eq_abs]
    have h1 : |Q w z'| ≤ B := hQbd w z'
    have h2 : ‖secDeriv K w x‖ ≤ D := (secDeriv_norm_le w x).trans (hD (w, x))
    exact mul_le_mul h1 h2 (norm_nonneg _) hB0
  · exact integrable_const (B * D)
  · filter_upwards with w
    intro x _
    show HasFDerivAt (fun x0 : Phase => K w x0 * Q w z') ((Q w z') • secDeriv K w x) x
    have hdiffK : DifferentiableAt ℝ (fun q : Phase × Phase => K q.1 q.2) (w, x) :=
      (hKdiff.differentiable one_ne_zero) (w, x)
    have h1 : HasFDerivAt (fun x0 : Phase => K w x0) (secDeriv K w x) x :=
      hasFDerivAt_section_snd w x hdiffK
    have h2 : HasFDerivAt (fun x0 : Phase => Q w z' * K w x0)
        ((Q w z') • secDeriv K w x) x := h1.const_mul (Q w z')
    have heq : (fun x0 : Phase => Q w z' * K w x0) = fun x0 => K w x0 * Q w z' := by
      funext x0; ring
    rwa [heq] at h2

/-- Norm bound for the first-variable derivative of the `T_v^* Q`
composition kernel. -/
lemma adjComp_fderiv_norm_le
    {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K Q : Phase → Phase → ℝ} {CK B : ℝ}
    (hCK0 : 0 ≤ CK) (hB0 : 0 ≤ B)
    (hKdiff : ContDiff ℝ 1 (fun p : Phase × Phase => K p.1 p.2))
    (hKbd : ∀ z z' : Phase, |K z z'| ≤ CK)
    (hQcont : Continuous (fun p : Phase × Phase => Q p.1 p.2))
    (hQbd : ∀ z z' : Phase, |Q z z'| ≤ B)
    (hKD : ∃ D : ℝ, 0 ≤ D ∧ ∀ p : Phase × Phase,
      ‖fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) p‖ ≤ D)
    (z z' : Phase) :
    ‖fderiv ℝ (fun z0 : Phase => ∫ w : Phase, K w z0 * Q w z' ∂μ) z‖ ≤
      ∫ w : Phase, |Q w z'| * ‖secDeriv K w z‖ ∂μ := by
  obtain ⟨D, hD0, hD⟩ := hKD
  have hder := adjComp_hasFDerivAt_first (μ := μ) hCK0 hB0 hKdiff hKbd hQcont hQbd
    ⟨D, hD0, hD⟩ z z'
  rw [hder.fderiv]
  have hcont : Continuous (fun w : Phase => (Q w z') • secDeriv K w z) := by
    have hKf : Continuous (fun p : Phase × Phase =>
        fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) p) :=
      hKdiff.continuous_fderiv one_ne_zero
    have hsec : Continuous (fun w : Phase => secDeriv K w z) := by
      unfold secDeriv
      have hmap : Continuous (fun w : Phase => ((w, z) : Phase × Phase)) :=
        continuous_id.prodMk continuous_const
      exact (hKf.comp hmap).clm_comp continuous_const
    have hQw : Continuous (fun w : Phase => Q w z') :=
      hQcont.comp (continuous_id.prodMk continuous_const)
    exact hQw.smul hsec
  have hint : Integrable (fun w : Phase => (Q w z') • secDeriv K w z) μ := by
    refine Integrable.of_bound hcont.aestronglyMeasurable (B * D) ?_
    filter_upwards with w
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hQbd w z') ((secDeriv_norm_le w z).trans (hD (w, z)))
      (norm_nonneg _) hB0
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono_ae hint.norm ?_ (Filter.Eventually.of_forall fun w => ?_)
  · -- integrability of the majorant `|Q w z'| * ‖secDeriv K w z‖`
    have hsec_cont : Continuous (fun w : Phase => ‖secDeriv K w z‖) := by
      have hKf : Continuous (fun p : Phase × Phase =>
          fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) p) :=
        hKdiff.continuous_fderiv one_ne_zero
      have hsec : Continuous (fun w : Phase => secDeriv K w z) := by
        unfold secDeriv
        have hmap : Continuous (fun w : Phase => ((w, z) : Phase × Phase)) :=
          continuous_id.prodMk continuous_const
        exact (hKf.comp hmap).clm_comp continuous_const
      exact hsec.norm
    have hQw : Continuous (fun w : Phase => |Q w z'|) :=
      (hQcont.comp (continuous_id.prodMk continuous_const)).abs
    refine Integrable.of_bound (hQw.mul hsec_cont).aestronglyMeasurable (B * D) ?_
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ |Q w z'| * ‖secDeriv K w z‖)]
    have h1 : |Q w z'| ≤ B := hQbd w z'
    have h2 : ‖secDeriv K w z‖ ≤ D := (secDeriv_norm_le w z).trans (hD (w, z))
    exact mul_le_mul h1 h2 (norm_nonneg _) hB0
  · simp only [Real.norm_eq_abs, norm_smul, Real.norm_eq_abs]
    exact le_of_eq rfl

/-- Differentiability in the first variable of the `Q T_v` composition
kernel. -/
lemma rightComp_hasFDerivAt_first
    {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K Q : Phase → Phase → ℝ} {CK B : ℝ}
    (hCK0 : 0 ≤ CK) (hB0 : 0 ≤ B)
    (hKcont : Continuous (fun p : Phase × Phase => K p.1 p.2))
    (hKbd : ∀ z z' : Phase, |K z z'| ≤ CK)
    (hQdiff : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2))
    (hQbd : ∀ z z' : Phase, |Q z z'| ≤ B)
    (hQD : ∃ D : ℝ, 0 ≤ D ∧ ∀ p : Phase × Phase,
      ‖fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) p‖ ≤ D)
    (z z' : Phase) :
    HasFDerivAt (fun z0 : Phase => ∫ w : Phase, Q z0 w * K w z' ∂μ)
      (∫ w : Phase, (K w z') • fstDeriv Q z w ∂μ) z := by
  obtain ⟨D, hD0, hD⟩ := hQD
  let F : Phase → Phase → ℝ := fun z0 w => Q z0 w * K w z'
  let F' : Phase → Phase → Phase →L[ℝ] ℝ := fun z0 w => (K w z') • fstDeriv Q z0 w
  have hQcont : Continuous (fun p : Phase × Phase => Q p.1 p.2) := hQdiff.continuous
  have hFcont : ∀ z0 : Phase, Continuous (fun w : Phase => Q z0 w * K w z') := by
    intro z0
    have h1 : Continuous (fun w : Phase => Q z0 w) :=
      hQcont.comp (continuous_const.prodMk continuous_id)
    have h2 : Continuous (fun w : Phase => K w z') :=
      hKcont.comp (continuous_id.prodMk continuous_const)
    exact h1.mul h2
  have hF'cont : ∀ z0 : Phase, Continuous (fun w : Phase => (K w z') • fstDeriv Q z0 w) := by
    intro z0
    have hQf : Continuous (fun p : Phase × Phase =>
        fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) p) :=
      hQdiff.continuous_fderiv one_ne_zero
    have hfst : Continuous (fun w : Phase => fstDeriv Q z0 w) := by
      unfold fstDeriv
      have hmap : Continuous (fun w : Phase => ((z0, w) : Phase × Phase)) :=
        continuous_const.prodMk continuous_id
      exact (hQf.comp hmap).clm_comp continuous_const
    have hKw : Continuous (fun w : Phase => K w z') :=
      hKcont.comp (continuous_id.prodMk continuous_const)
    exact hKw.smul hfst
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := μ) (𝕜 := ℝ) (E := ℝ) (H := Phase) (α := Phase)
    (F := F) (F' := F') (bound := fun _ => CK * D)
    (s := (univ : Set Phase)) (x₀ := z) Filter.univ_mem ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards with x
    exact (hFcont x).aestronglyMeasurable
  · refine Integrable.of_bound (hFcont z).aestronglyMeasurable (B * CK) ?_
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hQbd z w) (hKbd w z') (abs_nonneg _) hB0
  · exact (hF'cont z).aestronglyMeasurable
  · filter_upwards with w
    intro x _
    show ‖(K w z') • fstDeriv Q x w‖ ≤ CK * D
    rw [norm_smul, Real.norm_eq_abs]
    have h1 : |K w z'| ≤ CK := hKbd w z'
    have h2 : ‖fstDeriv Q x w‖ ≤ D := (fstDeriv_norm_le x w).trans (hD (x, w))
    exact mul_le_mul h1 h2 (norm_nonneg _) hCK0
  · exact integrable_const (CK * D)
  · filter_upwards with w
    intro x _
    show HasFDerivAt (fun x0 : Phase => Q x0 w * K w z') ((K w z') • fstDeriv Q x w) x
    have hdiffQ : DifferentiableAt ℝ (fun q : Phase × Phase => Q q.1 q.2) (x, w) :=
      (hQdiff.differentiable one_ne_zero) (x, w)
    have h1 : HasFDerivAt (fun x0 : Phase => Q x0 w) (fstDeriv Q x w) x :=
      hasFDerivAt_section_fst x w hdiffQ
    exact h1.mul_const (K w z')

/-- Norm bound for the first-variable derivative of the `Q T_v` composition
kernel. -/
lemma rightComp_fderiv_norm_le
    {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K Q : Phase → Phase → ℝ} {CK B : ℝ}
    (hCK0 : 0 ≤ CK) (hB0 : 0 ≤ B)
    (hKcont : Continuous (fun p : Phase × Phase => K p.1 p.2))
    (hKbd : ∀ z z' : Phase, |K z z'| ≤ CK)
    (hQdiff : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2))
    (hQbd : ∀ z z' : Phase, |Q z z'| ≤ B)
    (hQD : ∃ D : ℝ, 0 ≤ D ∧ ∀ p : Phase × Phase,
      ‖fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) p‖ ≤ D)
    (z z' : Phase) :
    ‖fderiv ℝ (fun z0 : Phase => ∫ w : Phase, Q z0 w * K w z' ∂μ) z‖ ≤
      ∫ w : Phase, ‖fstDeriv Q z w‖ * |K w z'| ∂μ := by
  obtain ⟨D, hD0, hD⟩ := hQD
  have hder := rightComp_hasFDerivAt_first (μ := μ) hCK0 hB0 hKcont hKbd hQdiff hQbd
    ⟨D, hD0, hD⟩ z z'
  rw [hder.fderiv]
  have hQf : Continuous (fun p : Phase × Phase =>
      fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) p) :=
    hQdiff.continuous_fderiv one_ne_zero
  have hfst_cont : Continuous (fun w : Phase => ‖fstDeriv Q z w‖) := by
    have hfst : Continuous (fun w : Phase => fstDeriv Q z w) := by
      unfold fstDeriv
      have hmap : Continuous (fun w : Phase => ((z, w) : Phase × Phase)) :=
        continuous_const.prodMk continuous_id
      exact (hQf.comp hmap).clm_comp continuous_const
    exact hfst.norm
  have hcont : Continuous (fun w : Phase => (K w z') • fstDeriv Q z w) := by
    have hKw : Continuous (fun w : Phase => K w z') :=
      hKcont.comp (continuous_id.prodMk continuous_const)
    have hfst : Continuous (fun w : Phase => fstDeriv Q z w) := by
      unfold fstDeriv
      have hmap : Continuous (fun w : Phase => ((z, w) : Phase × Phase)) :=
        continuous_const.prodMk continuous_id
      exact (hQf.comp hmap).clm_comp continuous_const
    exact hKw.smul hfst
  have hint : Integrable (fun w : Phase => (K w z') • fstDeriv Q z w) μ := by
    refine Integrable.of_bound hcont.aestronglyMeasurable (CK * D) ?_
    filter_upwards with w
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hKbd w z') ((fstDeriv_norm_le z w).trans (hD (z, w)))
      (norm_nonneg _) hCK0
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono_ae hint.norm ?_ (Filter.Eventually.of_forall fun w => ?_)
  · have hmaj_cont : Continuous (fun w : Phase => ‖fstDeriv Q z w‖ * |K w z'|) := by
      have hKw : Continuous (fun w : Phase => |K w z'|) :=
        (hKcont.comp (continuous_id.prodMk continuous_const)).abs
      exact hfst_cont.mul hKw
    refine Integrable.of_bound hmaj_cont.aestronglyMeasurable (D * CK) ?_
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖fstDeriv Q z w‖ * |K w z'|)]
    have h1 : ‖fstDeriv Q z w‖ ≤ D := (fstDeriv_norm_le z w).trans (hD (z, w))
    have h2 : |K w z'| ≤ CK := hKbd w z'
    exact mul_le_mul h1 h2 (abs_nonneg _) hD0
  · simp only [norm_smul, Real.norm_eq_abs]
    exact le_of_eq (mul_comm _ _)

end RieszChaos.ProofsB.E3
