module

public import RieszChaos.ProofsB.E4Inc.E4IncPhysBoundsCore

public import RieszChaos.ProofsB.E4Inc.E4IncPhysDefs
public import RieszChaos.Proofs.RegKernelFlow
public import RieszChaos.ProofsB.E3Grad.PhysicalGradMeas
public import RieszChaos.ProofsB.M2L2Minkowski

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.E4Inc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E3

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
variable {Φ : ℝ → ℝ → Phase → Phase}

/-- Pointwise gradient bound with an explicit constant taken from the record
field `Pkernel_phase_deriv_bounded`. -/
lemma qKernelD_gradNormKernel_le_record
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    {s t t' : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (ht' : t' ∈ softTimeInterval T0) {Cp : ℝ}
    (hCp : ∀ N : ℕ, 1 ≤ N → ∀ s ∈ softTimeInterval T0,
      ∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
        ‖fderiv ℝ (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2)
          (z, z')‖ ≤ Cp / (softCutoffScale σ N) ^ 3)
    (w w' : Phase) :
    gradNormKernel (qKernelD D N s t t') w w' ≤
      2 * Cp / (softCutoffScale σ N) ^ 3 := by
  have hd0 : 0 < softCutoffScale σ N := softCutoffScale_pos (by omega)
  have h1 : ‖fderiv ℝ (fun p : Phase × Phase => D.ops.Pkernel N s t' p.1 p.2)
      (w, w')‖ ≤ Cp / softCutoffScale σ N ^ 3 := hCp N hN s hs t' ht' w w'
  have h2 : ‖fderiv ℝ (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2)
      (w, w')‖ ≤ Cp / softCutoffScale σ N ^ 3 := hCp N hN s hs t ht w w'
  have hpair : fderiv ℝ (fun p : Phase × Phase => qKernelD D N s t t' p.1 p.2) (w, w') =
      fderiv ℝ (fun p : Phase × Phase => D.ops.Pkernel N s t' p.1 p.2) (w, w') -
        fderiv ℝ (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2) (w, w') := by
    have h1d : DifferentiableAt ℝ
        (fun p : Phase × Phase => D.ops.Pkernel N s t' p.1 p.2) (w, w') :=
      ((D.ops.Pkernel_phase_contDiff N s hs t' ht').differentiable one_ne_zero) (w, w')
    have h2d : DifferentiableAt ℝ
        (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2) (w, w') :=
      ((D.ops.Pkernel_phase_contDiff N s hs t ht).differentiable one_ne_zero) (w, w')
    have hsub := fderiv_sub h1d h2d
    have hfun : (fun p : Phase × Phase => qKernelD D N s t t' p.1 p.2) =
        (fun p : Phase × Phase => D.ops.Pkernel N s t' p.1 p.2) -
          (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2) := by
      funext p; rfl
    rw [hfun, hsub]
  have hslice : gradNormKernel (qKernelD D N s t t') w w' =
      ‖(fderiv ℝ (fun p : Phase × Phase => qKernelD D N s t t' p.1 p.2) (w, w')).comp
        (ContinuousLinearMap.inl ℝ Phase Phase)‖ := by
    unfold gradNormKernel
    have hKd : DifferentiableAt ℝ
        (fun p : Phase × Phase => qKernelD D N s t t' p.1 p.2) (w, w') :=
      ((qKernelD_contDiff_phase D (N := N) hs ht ht').differentiable one_ne_zero) _
    have hlin : HasFDerivAt (fun x : Phase => (x, w'))
        (ContinuousLinearMap.inl ℝ Phase Phase) w := by
      simpa [ContinuousLinearMap.inl] using
        (hasFDerivAt_id w).prodMk (hasFDerivAt_const w' w)
    have hcomp := hKd.hasFDerivAt.comp w hlin
    exact congrArg norm hcomp.fderiv
  rw [hslice, hpair]
  have hinl : ‖(ContinuousLinearMap.inl ℝ Phase Phase : Phase →L[ℝ] Phase × Phase)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun h => ?_)
    simp [ContinuousLinearMap.inl]
  calc ‖(fderiv ℝ (fun p : Phase × Phase => D.ops.Pkernel N s t' p.1 p.2) (w, w') -
          fderiv ℝ (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2) (w, w')).comp
          (ContinuousLinearMap.inl ℝ Phase Phase)‖
      ≤ ‖fderiv ℝ (fun p : Phase × Phase => D.ops.Pkernel N s t' p.1 p.2) (w, w') -
          fderiv ℝ (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2) (w, w')‖ *
          ‖ContinuousLinearMap.inl ℝ Phase Phase‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (Cp / softCutoffScale σ N ^ 3 + Cp / softCutoffScale σ N ^ 3) * 1 := by
        apply mul_le_mul
        · exact (norm_sub_le _ _).trans (add_le_add h1 h2)
        · exact hinl
        · exact norm_nonneg _
        · exact add_nonneg (le_trans (norm_nonneg _) h1)
            (le_trans (norm_nonneg _) h2)
    _ = 2 * Cp / softCutoffScale σ N ^ 3 := by ring

lemma measurable_beG_physIncrementKernel_sq
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} {s t t' : ℝ}
    (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (ht' : t' ∈ softTimeInterval T0) :
    Measurable (fun p : Phase × Phase =>
      ‖beG (physIncrementKernel D N s t t') p.1 p.2‖ ^ 2) :=
  ((beG_physIncrementKernel_measurable (N := N) D hs ht ht').norm).pow_const 2

lemma measurable_gradNormKernel_qKernelD_sq
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ)
    {s t t' : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (ht' : t' ∈ softTimeInterval T0) :
    Measurable (fun p : Phase × Phase =>
      (gradNormKernel (qKernelD D N s t t') p.1 p.2) ^ 2) :=
  (measurable_gradNormKernel_qKernelD D N hs ht ht').pow_const 2

lemma e4_phys_prob (D : ExactCoulombSetup σ T0 χ f)
    {s : ℝ} (hs : s ∈ softTimeInterval T0) :
    IsProbabilityMeasure (vlasovMeasure f s) := by
  have hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero D.base.limiting D.base.hT0
  haveI : IsProbabilityMeasure (vlasovMeasure f 0) := hprob0
  have hmap := (D.frame.pushes_measure s hs).map_eq
  rw [← hmap]
  infer_instance

lemma e4_integral_const_prob {μ : Measure Phase} [IsProbabilityMeasure μ] (c : ℝ) :
    ∫ _z : Phase, c ∂μ = c := by
  simp [integral_const, probReal_univ]

lemma abs_integral_le_of_nonneg_le {μ : Measure Phase} [IsProbabilityMeasure μ]
    {g : Phase → ℝ} {C : ℝ}
    (hint : Integrable g μ) (hbd : ∀ x, g x ≤ C) (hnn : ∀ x, 0 ≤ g x) :
    |∫ x, g x ∂μ| ≤ C := by
  have hle : ∫ x, g x ∂μ ≤ C := by
    have h := integral_mono hint (integrable_const C) hbd
    rwa [e4_integral_const_prob C] at h
  have h0 : 0 ≤ ∫ x, g x ∂μ := integral_nonneg hnn
  exact (abs_of_nonneg h0).trans_le hle

lemma measurable_beG_physIncrementKernel_slice_sq
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} {s t t' : ℝ}
    (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (ht' : t' ∈ softTimeInterval T0) (z : Phase) :
    Measurable (fun z' : Phase =>
      ‖beG (physIncrementKernel D N s t t') z z'‖ ^ 2) := by
  have hm := measurable_beG_physIncrementKernel_sq D (N := N) hs ht ht'
  have hpair : Measurable (fun z' : Phase => ((z, z') : Phase × Phase)) :=
    measurable_const.prodMk measurable_id
  have hcomp := hm.comp hpair
  convert hcomp using 1
  funext z'
  rfl

lemma measurable_gradNormKernel_qKernelD_slice_sq
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ)
    {s t t' : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (ht' : t' ∈ softTimeInterval T0) (w : Phase) :
    Measurable (fun w' : Phase =>
      (gradNormKernel (qKernelD D N s t t') w w') ^ 2) := by
  have hm := measurable_gradNormKernel_qKernelD_sq D N hs ht ht'
  have hpair : Measurable (fun w' : Phase => ((w, w') : Phase × Phase)) :=
    measurable_const.prodMk measurable_id
  have hcomp := hm.comp hpair
  convert hcomp using 1
  funext w'
  rfl

lemma integrable_beG_physIncrementKernel_slice_sq
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    {s t t' : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (ht' : t' ∈ softTimeInterval T0) (z : Phase) :
    Integrable (fun z' : Phase =>
      ‖beG (physIncrementKernel D N s t t') z z'‖ ^ 2) (vlasovMeasure f s) := by
  haveI := e4_phys_prob D hs
  obtain ⟨Cb, hCb0, hCb⟩ := physIncrementKernel_beG_bound (D := D) (N := N) hN
  refine integrable_bdd_prob (measurable_beG_physIncrementKernel_slice_sq D hs ht ht' z)
    (C := (Cb / (softCutoffScale σ N) ^ 3) ^ 2) (fun z' => ?_)
  rw [abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hCb s hs t ht t' ht' z z') 2

set_option maxHeartbeats 790000 in
/-- Squared `L²` bound for the velocity gradient of the physical increment
kernel, obtained from the canonical gradient bound by the backward-flow chain
rule and the measure-preserving change of variables. -/
theorem beG_physIncrementKernel_sq_integral_le
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    {s t t' : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (ht' : t' ∈ softTimeInterval T0) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ w : Phase, ‖fderiv ℝ (fun z : Phase => D.Φ 0 s z) w‖ ≤ M) :
    ∫ z : Phase, ∫ z' : Phase,
        ‖beG (physIncrementKernel D N s t t') z z'‖ ^ 2
          ∂(vlasovMeasure f s) ∂(vlasovMeasure f s) ≤
      M ^ 2 * (gradL2 (vlasovMeasure f 0) (qKernelD D N s t t')) ^ 2 := by
  have hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero D.base.limiting D.base.hT0
  haveI hprobs : IsProbabilityMeasure (vlasovMeasure f s) := by
    have hmap := (D.frame.pushes_measure s hs).map_eq
    rw [← hmap]
    infer_instance
  let φ : Phase → Phase := fun w => D.Φ 0 s w
  let Q := physIncrementKernel D N s t t'
  let G : Phase × Phase → ℝ := fun p => (gradNormKernel (qKernelD D N s t t') p.1 p.2) ^ 2
  have hφm : Measurable φ := (phiBackward_slice_contDiff D hs).continuous.measurable
  have hGm : Measurable G := measurable_gradNormKernel_qKernelD_sq D N hs ht ht'
  have hleft_joint : Measurable (fun p : Phase × Phase => ‖beG Q p.1 p.2‖ ^ 2) :=
    measurable_beG_physIncrementKernel_sq D hs ht ht'
  have hright_joint : Measurable (fun p : Phase × Phase =>
      M ^ 2 * G (φ p.1, φ p.2)) :=
    (hGm.comp ((hφm.comp measurable_fst).prodMk (hφm.comp measurable_snd))).const_mul (M ^ 2)
  -- pointwise chain bound
  have hpt : ∀ z z' : Phase, ‖beG Q z z'‖ ^ 2 ≤ M ^ 2 * G (φ z, φ z') := by
    intro z z'
    have h := beG_physIncrementKernel_norm_le_grad D hN hs ht ht' hM z z'
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
    have hM2 : 0 ≤ M ^ 2 := sq_nonneg M
    have hG0 : 0 ≤ G (φ z, φ z') := sq_nonneg _
    calc ‖beG Q z z'‖ ^ 2 ≤ (M * gradNormKernel (qKernelD D N s t t')
            (D.Φ 0 s z) (D.Φ 0 s z')) ^ 2 := hsq
      _ = M ^ 2 * G (φ z, φ z') := by rw [mul_pow]
  -- uniform bounds for integrability
  obtain ⟨Cb, hCb0, hCb⟩ := physIncrementKernel_beG_bound (D := D) (N := N) hN
  obtain ⟨Cp, hCp0, hCp⟩ := D.ops.Pkernel_phase_deriv_bounded
  have hd0 : 0 < softCutoffScale σ N := softCutoffScale_pos (by omega)
  have hGbd : ∀ p : Phase × Phase, G p ≤ (2 * Cp / (softCutoffScale σ N) ^ 3) ^ 2 := by
    intro p
    exact pow_le_pow_left₀ (norm_nonneg _)
      (qKernelD_gradNormKernel_le_record D hN hs ht ht' hCp p.1 p.2) 2
  have hleft_int_slice : ∀ z : Phase,
      Integrable (fun z' : Phase => ‖beG Q z z'‖ ^ 2) (vlasovMeasure f s) :=
    fun z => integrable_beG_physIncrementKernel_slice_sq D hN hs ht ht' z
  have hright_int_slice : ∀ z : Phase,
      Integrable (fun z' : Phase => M ^ 2 * G (φ z, φ z')) (vlasovMeasure f s) := by
    intro z
    have hm : Measurable (fun z' : Phase => M ^ 2 * G (φ z, φ z')) :=
      ((measurable_gradNormKernel_qKernelD_slice_sq D N hs ht ht' (φ z)).comp hφm).const_mul (M ^ 2)
    refine integrable_bdd_prob hm
      (C := M ^ 2 * (2 * Cp / (softCutoffScale σ N) ^ 3) ^ 2) (fun z' => ?_)
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg M) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hGbd (φ z, φ z')) (sq_nonneg M)
  have hinner_le : ∀ z : Phase,
      ∫ z' : Phase, ‖beG Q z z'‖ ^ 2 ∂(vlasovMeasure f s) ≤
        ∫ z' : Phase, M ^ 2 * G (φ z, φ z') ∂(vlasovMeasure f s) := by
    intro z
    exact integral_mono (hleft_int_slice z) (hright_int_slice z) (fun z' => hpt z z')
  -- outer integrability
  have hleft_outer_m : Measurable (fun z : Phase =>
      ∫ z' : Phase, ‖beG Q z z'‖ ^ 2 ∂(vlasovMeasure f s)) :=
    (hleft_joint.stronglyMeasurable.integral_prod_right').measurable
  have hright_outer_m : Measurable (fun z : Phase =>
      ∫ z' : Phase, M ^ 2 * G (φ z, φ z') ∂(vlasovMeasure f s)) :=
    (hright_joint.stronglyMeasurable.integral_prod_right').measurable
  have hleft_outer_int : Integrable (fun z : Phase =>
      ∫ z' : Phase, ‖beG Q z z'‖ ^ 2 ∂(vlasovMeasure f s)) (vlasovMeasure f s) := by
    haveI := e4_phys_prob D hs
    have hbound : ∀ z : Phase,
        |∫ z' : Phase, ‖beG Q z z'‖ ^ 2 ∂(vlasovMeasure f s)| ≤
          (Cb / (softCutoffScale σ N) ^ 3) ^ 2 := by
      intro z
      refine abs_integral_le_of_nonneg_le (hleft_int_slice z) (fun z' => ?_)
        (fun z' => sq_nonneg _)
      have h := hCb s hs t ht t' ht' z z'
      exact pow_le_pow_left₀ (norm_nonneg _) h 2
    exact (integrable_bdd_prob hleft_outer_m hbound)
  -- right outer integrand
  have hright_outer_int : Integrable (fun z : Phase =>
      ∫ z' : Phase, M ^ 2 * G (φ z, φ z') ∂(vlasovMeasure f s)) (vlasovMeasure f s) := by
    haveI := e4_phys_prob D hs
    have hbound : ∀ z : Phase,
        |∫ z' : Phase, M ^ 2 * G (φ z, φ z') ∂(vlasovMeasure f s)| ≤
          M ^ 2 * (2 * Cp / (softCutoffScale σ N) ^ 3) ^ 2 := by
      intro z
      refine abs_integral_le_of_nonneg_le (hright_int_slice z) (fun z' => ?_)
        (fun z' => mul_nonneg (sq_nonneg M) (sq_nonneg _))
      exact mul_le_mul_of_nonneg_left (hGbd (φ z, φ z')) (sq_nonneg M)
    exact (integrable_bdd_prob hright_outer_m hbound)
  -- combine the two iterated integrals
  have houter_le :
      ∫ z : Phase, ∫ z' : Phase, ‖beG Q z z'‖ ^ 2
          ∂(vlasovMeasure f s) ∂(vlasovMeasure f s) ≤
        ∫ z : Phase, ∫ z' : Phase, M ^ 2 * G (φ z, φ z')
          ∂(vlasovMeasure f s) ∂(vlasovMeasure f s) :=
    integral_mono hleft_outer_int hright_outer_int hinner_le
  -- change of variables in the right-hand side
  have hinner_change : ∀ z : Phase,
      ∫ z' : Phase, M ^ 2 * G (φ z, φ z') ∂(vlasovMeasure f s) =
        M ^ 2 * ∫ w' : Phase, G (φ z, w') ∂(vlasovMeasure f 0) := by
    intro z
    have hmap : MeasurePreserving (fun z' : Phase => φ z') (vlasovMeasure f s)
        (vlasovMeasure f 0) := D.frame.pushes_measure_backward s hs
    have hfun_meas : AEStronglyMeasurable (fun w' : Phase => G (φ z, w'))
        (Measure.map φ (vlasovMeasure f s)) := by
      rw [hmap.map_eq]
      exact (hGm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have h1 := integral_map (hmap.measurable.aemeasurable) (μ := vlasovMeasure f s)
      (φ := φ) (f := fun w' : Phase => G (φ z, w')) hfun_meas
    rw [hmap.map_eq] at h1
    calc ∫ z' : Phase, M ^ 2 * G (φ z, φ z') ∂(vlasovMeasure f s)
        = M ^ 2 * ∫ z' : Phase, G (φ z, φ z') ∂(vlasovMeasure f s) :=
          integral_const_mul _ _
      _ = M ^ 2 * ∫ w' : Phase, G (φ z, w') ∂(vlasovMeasure f 0) := by
          rw [h1]
  have hHm : Measurable (fun w : Phase => ∫ w' : Phase, G (w, w') ∂(vlasovMeasure f 0)) :=
    (hGm.stronglyMeasurable.integral_prod_right').measurable
  have hH_aemeas : AEStronglyMeasurable
      (fun w : Phase => ∫ w' : Phase, G (w, w') ∂(vlasovMeasure f 0))
      (vlasovMeasure f 0) := hHm.aestronglyMeasurable
  have houter_change :
      ∫ z : Phase, M ^ 2 * ∫ w' : Phase, G (φ z, w') ∂(vlasovMeasure f 0)
          ∂(vlasovMeasure f s) =
        M ^ 2 * ∫ w : Phase, ∫ w' : Phase, G (w, w')
          ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0) := by
    have hmap := D.frame.pushes_measure_backward s hs
    have hH_aemeas' : AEStronglyMeasurable
        (fun w : Phase => ∫ w' : Phase, G (w, w') ∂(vlasovMeasure f 0))
        (Measure.map φ (vlasovMeasure f s)) := by
      rw [hmap.map_eq]; exact hH_aemeas
    have h1 := integral_map (hmap.measurable.aemeasurable)
      (μ := vlasovMeasure f s) (φ := φ)
      (f := fun w : Phase => ∫ w' : Phase, G (w, w') ∂(vlasovMeasure f 0)) hH_aemeas'
    rw [hmap.map_eq] at h1
    calc ∫ z : Phase, M ^ 2 * ∫ w' : Phase, G (φ z, w') ∂(vlasovMeasure f 0)
          ∂(vlasovMeasure f s)
        = M ^ 2 * ∫ z : Phase, (∫ w' : Phase, G (φ z, w') ∂(vlasovMeasure f 0))
            ∂(vlasovMeasure f s) := integral_const_mul _ _
      _ = M ^ 2 * ∫ w : Phase, (∫ w' : Phase, G (w, w') ∂(vlasovMeasure f 0))
            ∂(vlasovMeasure f 0) := by rw [h1]
  have hright_eq :
      ∫ z : Phase, ∫ z' : Phase, M ^ 2 * G (φ z, φ z')
          ∂(vlasovMeasure f s) ∂(vlasovMeasure f s) =
        M ^ 2 * ∫ w : Phase, ∫ w' : Phase, G (w, w')
          ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0) := by
    calc ∫ z : Phase, ∫ z' : Phase, M ^ 2 * G (φ z, φ z')
          ∂(vlasovMeasure f s) ∂(vlasovMeasure f s)
        = ∫ z : Phase, M ^ 2 * ∫ w' : Phase, G (φ z, w')
            ∂(vlasovMeasure f 0) ∂(vlasovMeasure f s) := by
          congr 1; funext z; exact hinner_change z
      _ = _ := houter_change
  have hgrad_sq : (gradL2 (vlasovMeasure f 0) (qKernelD D N s t t')) ^ 2 =
      ∫ w : Phase, ∫ w' : Phase, G (w, w')
        ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0) := by
    unfold gradL2 G
    rw [Real.sq_sqrt (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)]
  calc ∫ z : Phase, ∫ z' : Phase,
        ‖beG (physIncrementKernel D N s t t') z z'‖ ^ 2
          ∂(vlasovMeasure f s) ∂(vlasovMeasure f s)
      ≤ ∫ z : Phase, ∫ z' : Phase, M ^ 2 * G (φ z, φ z')
          ∂(vlasovMeasure f s) ∂(vlasovMeasure f s) := houter_le
    _ = M ^ 2 * ∫ w : Phase, ∫ w' : Phase, G (w, w')
          ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0) := hright_eq
    _ = M ^ 2 * (gradL2 (vlasovMeasure f 0) (qKernelD D N s t t')) ^ 2 := by
        rw [hgrad_sq]


end RieszChaos.ProofsB.E4Inc
