module

public import RieszChaos.ProofsB.E3.Defs
public import RieszChaos.ProofsB.E3.CanonFacts
public import RieszChaos.ProofsB.E3.SchurAux
public import RieszChaos.ProofsB.ECKernelRep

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

/-! ### The physical `Pkernel` difference and the canonical difference -/

lemma qKernel_apply
    (hb : ExactCoulombBase σ T0 χ f) (hΦ : IsSoftVlasovFrameOn T0 f Φ)
    (N : ℕ) (s t t' : ℝ) (z z' : Phase) :
    qKernel hb hΦ N s t t' z z' =
      m6CanonP hb hΦ N s t' z z' - m6CanonP hb hΦ N s t z z' := rfl

lemma qKernelD_apply
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) (s t t' : ℝ) (z z' : Phase) :
    qKernelD D N s t t' z z' =
      D.ops.Pkernel N s t' z z' - D.ops.Pkernel N s t z z' := rfl

lemma qKernel_self_eq_zero
    (hb : ExactCoulombBase σ T0 χ f) (hΦ : IsSoftVlasovFrameOn T0 f Φ)
    (N : ℕ) (s t : ℝ) : qKernel hb hΦ N s t t = 0 := by
  funext z z'
  simp [qKernel]

lemma qKernelD_self_eq_zero
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) (s t : ℝ) :
    qKernelD D N s t t = 0 := by
  funext z z'
  simp [qKernelD]

/-- The physical `Pkernel` difference agrees pointwise with the canonical
difference `qKernel` on the soft time box (for `N ≥ 1`). -/
lemma qKernelD_eq_qKernel (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    {s t t' : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (ht' : t' ∈ softTimeInterval T0) :
    qKernelD D N s t t' = qKernel D.base D.frame N s t t' := by
  funext z z'
  simp only [qKernelD, qKernel]
  rw [exactCoulomb_Pkernel_eq_canon D hN hs ht' z z',
    exactCoulomb_Pkernel_eq_canon D hN hs ht z z']

/-! ### Phase regularity of the canonical and physical kernels -/

set_option maxHeartbeats 400000 in
/-- The canonical kernel `m6CanonP` is `C¹` in the phase pair. -/
lemma m6CanonP_contDiff_phase_bridge (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) {N : ℕ} (hN : 1 ≤ N) (s t : ℝ) :
    ContDiff ℝ 1 (fun p : Phase × Phase => m6CanonP hb hΦ N s t p.1 p.2) := by
  have hf : SoftProfileCoulomb T0 f := hb.limiting
  have hT0 : 0 < T0 := hb.hT0
  have hχ : SmoothCutoff χ := hb.cutoff
  have hΦfields : SoftVlasovFrameFields T0 f Φ := m6_frameFields hΦ
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero hf hT0
  have hN0 : N ≠ 0 := by omega
  have hRs : 0 < softCutoffScale σ N := softCutoffScale_pos (σ := σ) (by omega)
  obtain ⟨M, hM0, hM⟩ := m6TX_exists_bound hb hΦ hN
  have hK : WKernel (vlasovMeasure f 0)
      (fun r z z' => regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f Φ
        (kpProj 0 T0 r) z z') :=
    m6W hf hΦfields hT0 hχ hRs
  have hcd := M6.kp11_kp10P_contDiff (Tx := m6TX hb hΦ N)
    hK (m6TX_cont hb hΦ hN) hM s t
  have heq : (fun p : Phase × Phase => m6CanonP hb hΦ N s t p.1 p.2) =
      fun p => kp10P hK (m6TX hb hΦ N) s t p.1 p.2 := by
    funext p
    dsimp only [m6CanonP]
    rw [dite_eq_right hN0]
  rw [heq]
  exact hcd

/-- The canonical difference kernel `qKernel` is `C¹` in the phase pair. -/
lemma qKernel_contDiff_phase
    (hb : ExactCoulombBase σ T0 χ f) (hΦ : IsSoftVlasovFrameOn T0 f Φ)
    {N : ℕ} (hN : 1 ≤ N) (s t t' : ℝ) :
    ContDiff ℝ 1 (fun p : Phase × Phase => qKernel hb hΦ N s t t' p.1 p.2) := by
  have h1 := m6CanonP_contDiff_phase_bridge hb hΦ hN s t'
  have h2 := m6CanonP_contDiff_phase_bridge hb hΦ hN s t
  have hsub : (fun p : Phase × Phase => qKernel hb hΦ N s t t' p.1 p.2) =
      (fun p : Phase × Phase => m6CanonP hb hΦ N s t' p.1 p.2) -
        (fun p : Phase × Phase => m6CanonP hb hΦ N s t p.1 p.2) := by
    funext p
    rfl
  rw [hsub]
  exact h1.sub h2

/-- The physical difference kernel `qKernelD` is `C¹` in the phase pair on
the soft time box (from the operator record fields). -/
lemma qKernelD_contDiff_phase (D : ExactCoulombSetup σ T0 χ f) {N : ℕ}
    {s t t' : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (ht' : t' ∈ softTimeInterval T0) :
    ContDiff ℝ 1 (fun p : Phase × Phase => qKernelD D N s t t' p.1 p.2) := by
  have h1 := D.ops.Pkernel_phase_contDiff N s hs t' ht'
  have h2 := D.ops.Pkernel_phase_contDiff N s hs t ht
  have hsub : (fun p : Phase × Phase => qKernelD D N s t t' p.1 p.2) =
      (fun p : Phase × Phase => D.ops.Pkernel N s t' p.1 p.2) -
        (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2) := by
    funext p
    rfl
  rw [hsub]
  exact h1.sub h2

/-! ### Measurability and continuity of the first-variable gradient -/

/-- If a kernel is `C¹` in the phase pair, then the squared norm of its
first-variable derivative is measurable for any product measure on phases. -/
lemma gradNormKernel_sq_aemeasurable_of_contDiff {μ : Measure Phase}
    {Q : Phase → Phase → ℝ}
    (hQ : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2)) :
    AEMeasurable (fun p : Phase × Phase => (gradNormKernel Q p.1 p.2) ^ 2)
      (μ.prod μ) := by
  have hcont_fd : Continuous (fun p : Phase × Phase =>
      fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) p) :=
    hQ.continuous_fderiv one_ne_zero
  have hfst_cont : Continuous (fun p : Phase × Phase => fstDeriv Q p.1 p.2) := by
    unfold fstDeriv
    have hmap : Continuous (fun p : Phase × Phase => (p.1, p.2)) := continuous_id
    exact (hcont_fd.comp hmap).clm_comp continuous_const
  have hmeas : Measurable (fun p : Phase × Phase =>
      (gradNormKernel Q p.1 p.2) ^ 2) := by
    have h1 : Measurable (fun p : Phase × Phase => ‖fstDeriv Q p.1 p.2‖) :=
      hfst_cont.norm.measurable
    have h2 := h1.mul h1
    convert h2 using 1
    funext p
    rw [Pi.mul_apply, pow_two]
    unfold gradNormKernel
    rw [fderiv_section_fst p.1 p.2 ((hQ.differentiable one_ne_zero) (p.1, p.2))]
  exact hmeas.aemeasurable

/-- If a kernel is `C¹` in the phase pair, its first-variable gradient norm
is continuous in the phase pair. -/
lemma gradNormKernel_continuous_of_contDiff {Q : Phase → Phase → ℝ}
    (hQ : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2)) :
    Continuous (fun p : Phase × Phase => gradNormKernel Q p.1 p.2) := by
  have hcont_fd : Continuous (fun p : Phase × Phase =>
      fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) p) :=
    hQ.continuous_fderiv one_ne_zero
  have hfst_cont : Continuous (fun p : Phase × Phase => fstDeriv Q p.1 p.2) := by
    unfold fstDeriv
    have hmap : Continuous (fun p : Phase × Phase => (p.1, p.2)) := continuous_id
    exact (hcont_fd.comp hmap).clm_comp continuous_const
  refine hfst_cont.norm.congr ?_
  intro p
  unfold gradNormKernel
  rw [fderiv_section_fst p.1 p.2 ((hQ.differentiable one_ne_zero) (p.1, p.2))]

lemma qKernel_gradNormKernel_continuous
    (hb : ExactCoulombBase σ T0 χ f) (hΦ : IsSoftVlasovFrameOn T0 f Φ)
    {N : ℕ} (hN : 1 ≤ N) (s t t' : ℝ) :
    Continuous (fun p : Phase × Phase => gradNormKernel (qKernel hb hΦ N s t t') p.1 p.2) :=
  gradNormKernel_continuous_of_contDiff (qKernel_contDiff_phase hb hΦ hN s t t')

lemma qKernelD_gradNormKernel_continuous (D : ExactCoulombSetup σ T0 χ f)
    {N : ℕ} {s t t' : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (ht' : t' ∈ softTimeInterval T0) :
    Continuous (fun p : Phase × Phase => gradNormKernel (qKernelD D N s t t') p.1 p.2) :=
  gradNormKernel_continuous_of_contDiff (qKernelD_contDiff_phase D hs ht ht')

lemma qKernel_gradNorm_sq_aemeasurable
    (hb : ExactCoulombBase σ T0 χ f) (hΦ : IsSoftVlasovFrameOn T0 f Φ)
    {N : ℕ} (hN : 1 ≤ N) (s t t' : ℝ) :
    AEMeasurable (fun p : Phase × Phase =>
        (gradNormKernel (qKernel hb hΦ N s t t') p.1 p.2) ^ 2)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) :=
  gradNormKernel_sq_aemeasurable_of_contDiff (qKernel_contDiff_phase hb hΦ hN s t t')

lemma qKernelD_gradNorm_sq_aemeasurable (D : ExactCoulombSetup σ T0 χ f)
    {N : ℕ} {s t t' : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (ht' : t' ∈ softTimeInterval T0) :
    AEMeasurable (fun p : Phase × Phase =>
        (gradNormKernel (qKernelD D N s t t') p.1 p.2) ^ 2)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) :=
  gradNormKernel_sq_aemeasurable_of_contDiff (qKernelD_contDiff_phase D hs ht ht')

/-! ### Joint continuity in the time parameters -/

/-- The canonical difference kernel is jointly continuous in all five
arguments. -/
lemma qKernel_continuous_joint
    (hb : ExactCoulombBase σ T0 χ f) (hΦ : IsSoftVlasovFrameOn T0 f Φ)
    {N : ℕ} (hN : 1 ≤ N) :
    Continuous (fun q : ((ℝ × ℝ) × ℝ) × (Phase × Phase) =>
      qKernel hb hΦ N q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2) := by
  have hjoint := SoftGrad.m6CanonP_continuous_joint hb hΦ hN
  have h1 : Continuous (fun q : ((ℝ × ℝ) × ℝ) × (Phase × Phase) =>
      m6CanonP hb hΦ N q.1.1.1 q.1.2 q.2.1 q.2.2) := by
    have h := hjoint.comp (f := fun q : ((ℝ × ℝ) × ℝ) × (Phase × Phase) =>
      (((q.1.1.1, q.1.2)), q.2)) (by fun_prop)
    simpa only [Function.comp_def] using h
  have h2 : Continuous (fun q : ((ℝ × ℝ) × ℝ) × (Phase × Phase) =>
      m6CanonP hb hΦ N q.1.1.1 q.1.1.2 q.2.1 q.2.2) := by
    have h := hjoint.comp (f := fun q : ((ℝ × ℝ) × ℝ) × (Phase × Phase) =>
      (((q.1.1.1, q.1.1.2)), q.2)) (by fun_prop)
    simpa only [Function.comp_def] using h
  have hsub : Continuous (fun q : ((ℝ × ℝ) × ℝ) × (Phase × Phase) =>
      m6CanonP hb hΦ N q.1.1.1 q.1.2 q.2.1 q.2.2 -
        m6CanonP hb hΦ N q.1.1.1 q.1.1.2 q.2.1 q.2.2) :=
    (h1.sub h2).congr (fun q => rfl)
  simpa only [qKernel] using hsub

/-- The physical difference kernel is jointly continuous on the soft time
box (from the operator record field `Pkernel_joint_continuous`). -/
lemma qKernelD_continuousOn_joint (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) :
    ContinuousOn (fun q : ((ℝ × ℝ) × ℝ) × (Phase × Phase) =>
      qKernelD D N q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2)
      (((softTimeInterval T0 ×ˢ softTimeInterval T0) ×ˢ softTimeInterval T0) ×ˢ
        (Set.univ : Set (Phase × Phase))) := by
  have hjoint := D.ops.Pkernel_joint_continuous N
  have h1 : ContinuousOn (fun q : ((ℝ × ℝ) × ℝ) × (Phase × Phase) =>
      D.ops.Pkernel N q.1.1.1 q.1.2 q.2.1 q.2.2)
      (((softTimeInterval T0 ×ˢ softTimeInterval T0) ×ˢ softTimeInterval T0) ×ˢ
        (Set.univ : Set (Phase × Phase))) :=
    hjoint.comp (f := fun q : ((ℝ × ℝ) × ℝ) × (Phase × Phase) =>
      (((q.1.1.1, q.1.2)), q.2))
      ((by fun_prop : Continuous fun q : ((ℝ × ℝ) × ℝ) × (Phase × Phase) =>
        (((q.1.1.1, q.1.2)), q.2)).continuousOn)
      (fun q hq => ⟨⟨hq.1.1.1, hq.1.2⟩, Set.mem_univ _⟩)
  have h2 : ContinuousOn (fun q : ((ℝ × ℝ) × ℝ) × (Phase × Phase) =>
      D.ops.Pkernel N q.1.1.1 q.1.1.2 q.2.1 q.2.2)
      (((softTimeInterval T0 ×ˢ softTimeInterval T0) ×ˢ softTimeInterval T0) ×ˢ
        (Set.univ : Set (Phase × Phase))) :=
    hjoint.comp (f := fun q : ((ℝ × ℝ) × ℝ) × (Phase × Phase) =>
      (((q.1.1.1, q.1.1.2)), q.2))
      ((by fun_prop : Continuous fun q : ((ℝ × ℝ) × ℝ) × (Phase × Phase) =>
        (((q.1.1.1, q.1.1.2)), q.2)).continuousOn)
      (fun q hq => ⟨⟨hq.1.1.1, hq.1.1.2⟩, Set.mem_univ _⟩)
  have hsub : ContinuousOn (fun q : ((ℝ × ℝ) × ℝ) × (Phase × Phase) =>
      D.ops.Pkernel N q.1.1.1 q.1.2 q.2.1 q.2.2 -
        D.ops.Pkernel N q.1.1.1 q.1.1.2 q.2.1 q.2.2)
      (((softTimeInterval T0 ×ˢ softTimeInterval T0) ×ˢ softTimeInterval T0) ×ˢ
        (Set.univ : Set (Phase × Phase))) :=
    ContinuousOn.congr (h1.sub h2) (fun q _ => rfl)
  simpa only [qKernelD] using hsub

/-! ### Transport of the functionals across the physical bridge -/

lemma gradL2_qKernelD_eq_qKernel (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    {s t t' : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (ht' : t' ∈ softTimeInterval T0) :
    gradL2 (vlasovMeasure f 0) (qKernelD D N s t t') =
      gradL2 (vlasovMeasure f 0) (qKernel D.base D.frame N s t t') := by
  rw [qKernelD_eq_qKernel D hN hs ht ht']

lemma rowSupL2_qKernelD_eq_qKernel (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    {s t t' : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (ht' : t' ∈ softTimeInterval T0) :
    rowSupL2 (vlasovMeasure f 0) (qKernelD D N s t t') =
      rowSupL2 (vlasovMeasure f 0) (qKernel D.base D.frame N s t t') := by
  rw [qKernelD_eq_qKernel D hN hs ht ht']

/-! ### Uniform finiteness of `gradL2` from the physical derivative bound -/

/-- If the first-variable gradient norm of a kernel is bounded by `D`, then
`gradL2 ≤ D` (given measurability of the squared gradient norm). -/
lemma gradL2_le_of_gradNorm_bound_const_bridge {μ : Measure Phase} [IsProbabilityMeasure μ]
    {Q : Phase → Phase → ℝ} {D : ℝ} (hD0 : 0 ≤ D)
    (hmeas : AEMeasurable (fun p : Phase × Phase =>
      (gradNormKernel Q p.1 p.2) ^ 2) (μ.prod μ))
    (hbdd : ∀ z z', gradNormKernel Q z z' ≤ D) :
    gradL2 μ Q ≤ D := by
  have hint : Integrable (fun p : Phase × Phase => (gradNormKernel Q p.1 p.2) ^ 2)
      (μ.prod μ) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable (D ^ 2) ?_
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbdd p.1 p.2) 2
  have hle_prod : ∫ p : Phase × Phase, (gradNormKernel Q p.1 p.2) ^ 2 ∂(μ.prod μ) ≤ D ^ 2 := by
    calc ∫ p : Phase × Phase, (gradNormKernel Q p.1 p.2) ^ 2 ∂(μ.prod μ)
        ≤ ∫ _p : Phase × Phase, (D ^ 2 : ℝ) ∂(μ.prod μ) := by
          refine integral_mono_ae hint (integrable_const (D ^ 2))
            (Filter.Eventually.of_forall fun p => ?_)
          exact pow_le_pow_left₀ (norm_nonneg _) (hbdd p.1 p.2) 2
      _ = D ^ 2 := by
          rw [integral_const]
          simp
  have hprod : ∫ p : Phase × Phase, (gradNormKernel Q p.1 p.2) ^ 2 ∂(μ.prod μ) =
      ∫ z : Phase, ∫ z' : Phase, (gradNormKernel Q z z') ^ 2 ∂μ ∂μ :=
    integral_prod _ hint
  unfold gradL2
  rw [← hprod]
  calc Real.sqrt (∫ p : Phase × Phase, (gradNormKernel Q p.1 p.2) ^ 2 ∂(μ.prod μ))
      ≤ Real.sqrt (D ^ 2) := Real.sqrt_le_sqrt hle_prod
    _ = D := Real.sqrt_sq hD0

/-- Uniform `O(d^{-3})` bound on `gradL2` of the physical difference kernel,
from the record field `Pkernel_phase_deriv_bounded`. -/
lemma gradL2_qKernelD_le_uniform (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ softTimeInterval T0, ∀ t ∈ softTimeInterval T0,
      ∀ t' ∈ softTimeInterval T0,
        gradL2 (vlasovMeasure f 0) (qKernelD D N s t t') ≤
          C / (softCutoffScale σ N) ^ 3 := by
  classical
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero D.base.limiting D.base.hT0
  have hd0 : 0 < softCutoffScale σ N := softCutoffScale_pos (σ := σ) (by omega)
  obtain ⟨Cp, hCp0, hCp⟩ := D.ops.Pkernel_phase_deriv_bounded
  refine ⟨2 * Cp, by positivity, ?_⟩
  intro s hs t ht t' ht'
  have hmeas : AEMeasurable (fun p : Phase × Phase =>
      (gradNormKernel (qKernelD D N s t t') p.1 p.2) ^ 2)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) :=
    qKernelD_gradNorm_sq_aemeasurable D hs ht ht'
  have hbdd : ∀ z z', gradNormKernel (qKernelD D N s t t') z z' ≤
      2 * Cp / (softCutoffScale σ N) ^ 3 := by
    intro z z'
    have hd1 := hCp N hN s hs t' ht' z z'
    have hd2 := hCp N hN s hs t ht z z'
    have hD1 : DifferentiableAt ℝ
        (fun y : Phase × Phase => D.ops.Pkernel N s t' y.1 y.2) (z, z') :=
      (D.ops.Pkernel_phase_contDiff N s hs t' ht').differentiable one_ne_zero (z, z')
    have hD2 : DifferentiableAt ℝ
        (fun y : Phase × Phase => D.ops.Pkernel N s t y.1 y.2) (z, z') :=
      (D.ops.Pkernel_phase_contDiff N s hs t ht).differentiable one_ne_zero (z, z')
    have hfd : fderiv ℝ (fun y : Phase × Phase => qKernelD D N s t t' y.1 y.2) (z, z') =
        fderiv ℝ (fun y : Phase × Phase => D.ops.Pkernel N s t' y.1 y.2) (z, z') -
          fderiv ℝ (fun y : Phase × Phase => D.ops.Pkernel N s t y.1 y.2) (z, z') := by
      have hfun : (fun y : Phase × Phase => qKernelD D N s t t' y.1 y.2) =
          (fun y : Phase × Phase => D.ops.Pkernel N s t' y.1 y.2) -
            (fun y : Phase × Phase => D.ops.Pkernel N s t y.1 y.2) := by
        funext y
        rfl
      rw [hfun, fderiv_sub hD1 hD2]
    have hfst : fderiv ℝ (fun w : Phase => qKernelD D N s t t' w z') z =
        fstDeriv (qKernelD D N s t t') z z' :=
      fderiv_section_fst z z'
        ((qKernelD_contDiff_phase D hs ht ht').differentiable one_ne_zero (z, z'))
    calc gradNormKernel (qKernelD D N s t t') z z'
        = ‖fstDeriv (qKernelD D N s t t') z z'‖ := by
          unfold gradNormKernel
          rw [hfst]
      _ ≤ ‖fderiv ℝ (fun y : Phase × Phase => qKernelD D N s t t' y.1 y.2) (z, z')‖ :=
          fstDeriv_norm_le z z'
      _ = ‖fderiv ℝ (fun y : Phase × Phase => D.ops.Pkernel N s t' y.1 y.2) (z, z') -
            fderiv ℝ (fun y : Phase × Phase => D.ops.Pkernel N s t y.1 y.2) (z, z')‖ := by
          rw [hfd]
      _ ≤ ‖fderiv ℝ (fun y : Phase × Phase => D.ops.Pkernel N s t' y.1 y.2) (z, z')‖ +
            ‖fderiv ℝ (fun y : Phase × Phase => D.ops.Pkernel N s t y.1 y.2) (z, z')‖ :=
          norm_sub_le _ _
      _ ≤ Cp / (softCutoffScale σ N) ^ 3 + Cp / (softCutoffScale σ N) ^ 3 :=
          add_le_add hd1 hd2
      _ = 2 * Cp / (softCutoffScale σ N) ^ 3 := by ring
  exact gradL2_le_of_gradNorm_bound_const_bridge (D := 2 * Cp / (softCutoffScale σ N) ^ 3)
    (by positivity) hmeas hbdd

/-- Uniform `O(d^{-3})` bound on `gradL2` of the canonical difference kernel,
from `m2_canonP_fderiv_all`. -/
lemma gradL2_qKernel_le_uniform
    (hb : ExactCoulombBase σ T0 χ f) (hΦ : IsSoftVlasovFrameOn T0 f Φ)
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ softTimeInterval T0, ∀ t ∈ softTimeInterval T0,
      ∀ t' ∈ softTimeInterval T0,
        gradL2 (vlasovMeasure f 0) (qKernel hb hΦ N s t t') ≤
          C / (softCutoffScale σ N) ^ 3 := by
  classical
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero hb.limiting hb.hT0
  have hd0 : 0 < softCutoffScale σ N := softCutoffScale_pos (σ := σ) (by omega)
  obtain ⟨Cp, hCp0, hCp⟩ := m2_canonP_fderiv_all hb hΦ
  refine ⟨2 * Cp, by positivity, ?_⟩
  intro s hs t ht t' ht'
  have hmeas : AEMeasurable (fun p : Phase × Phase =>
      (gradNormKernel (qKernel hb hΦ N s t t') p.1 p.2) ^ 2)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) :=
    qKernel_gradNorm_sq_aemeasurable hb hΦ hN s t t'
  have hbdd : ∀ z z', gradNormKernel (qKernel hb hΦ N s t t') z z' ≤
      2 * Cp / (softCutoffScale σ N) ^ 3 := by
    intro z z'
    have hd1 := hCp N hN s hs t' ht' z z'
    have hd2 := hCp N hN s hs t ht z z'
    have hD1 : DifferentiableAt ℝ
        (fun y : Phase × Phase => m6CanonP hb hΦ N s t' y.1 y.2) (z, z') :=
      (m6CanonP_contDiff_phase_bridge hb hΦ hN s t').differentiable one_ne_zero (z, z')
    have hD2 : DifferentiableAt ℝ
        (fun y : Phase × Phase => m6CanonP hb hΦ N s t y.1 y.2) (z, z') :=
      (m6CanonP_contDiff_phase_bridge hb hΦ hN s t).differentiable one_ne_zero (z, z')
    have hfd : fderiv ℝ (fun y : Phase × Phase => qKernel hb hΦ N s t t' y.1 y.2) (z, z') =
        fderiv ℝ (fun y : Phase × Phase => m6CanonP hb hΦ N s t' y.1 y.2) (z, z') -
          fderiv ℝ (fun y : Phase × Phase => m6CanonP hb hΦ N s t y.1 y.2) (z, z') := by
      have hfun : (fun y : Phase × Phase => qKernel hb hΦ N s t t' y.1 y.2) =
          (fun y : Phase × Phase => m6CanonP hb hΦ N s t' y.1 y.2) -
            (fun y : Phase × Phase => m6CanonP hb hΦ N s t y.1 y.2) := by
        funext y
        rfl
      rw [hfun, fderiv_sub hD1 hD2]
    have hfst : fderiv ℝ (fun w : Phase => qKernel hb hΦ N s t t' w z') z =
        fstDeriv (qKernel hb hΦ N s t t') z z' :=
      fderiv_section_fst z z'
        ((qKernel_contDiff_phase hb hΦ hN s t t').differentiable one_ne_zero (z, z'))
    calc gradNormKernel (qKernel hb hΦ N s t t') z z'
        = ‖fstDeriv (qKernel hb hΦ N s t t') z z'‖ := by
          unfold gradNormKernel
          rw [hfst]
      _ ≤ ‖fderiv ℝ (fun y : Phase × Phase => qKernel hb hΦ N s t t' y.1 y.2) (z, z')‖ :=
          fstDeriv_norm_le z z'
      _ = ‖fderiv ℝ (fun y : Phase × Phase => m6CanonP hb hΦ N s t' y.1 y.2) (z, z') -
            fderiv ℝ (fun y : Phase × Phase => m6CanonP hb hΦ N s t y.1 y.2) (z, z')‖ := by
          rw [hfd]
      _ ≤ ‖fderiv ℝ (fun y : Phase × Phase => m6CanonP hb hΦ N s t' y.1 y.2) (z, z')‖ +
            ‖fderiv ℝ (fun y : Phase × Phase => m6CanonP hb hΦ N s t y.1 y.2) (z, z')‖ :=
          norm_sub_le _ _
      _ ≤ Cp / (softCutoffScale σ N) ^ 3 + Cp / (softCutoffScale σ N) ^ 3 :=
          add_le_add hd1 hd2
      _ = 2 * Cp / (softCutoffScale σ N) ^ 3 := by ring
  exact gradL2_le_of_gradNorm_bound_const_bridge (D := 2 * Cp / (softCutoffScale σ N) ^ 3)
    (by positivity) hmeas hbdd
