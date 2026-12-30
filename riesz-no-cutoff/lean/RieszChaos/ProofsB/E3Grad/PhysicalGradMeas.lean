module

public import RieszChaos.ProofsB.E3Grad.PkernelBridge
public import RieszChaos.ProofsB.ECKernelDeriv
public import RieszChaos.ProofsB.ECPkernelDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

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

/-! ### Physical clamped difference kernel and its gradient measurability

The operator record only controls the physical kernel on the soft time box.
Clamping the three time parameters by `kpProj 0 T0` makes the kernel globally
defined and jointly continuous; Mathlib's parametric derivative measurability
then yields joint measurability of the first-variable gradient on all of
`((ℝ × ℝ) × ℝ) × (Phase × Phase)`. On the soft time box the clamped kernel
equals `qKernelD`, which discharges measurability of its gradient there. -/

/-- The physical difference kernel with its three time arguments clamped to
the soft time interval. -/
noncomputable def qKernelDclamp (D : ExactCoulombSetup σ T0 χ f) (N : ℕ)
    (s t t' : ℝ) : Phase → Phase → ℝ :=
  fun z z' =>
    D.ops.Pkernel N (kpProj 0 T0 s) (kpProj 0 T0 t') z z' -
      D.ops.Pkernel N (kpProj 0 T0 s) (kpProj 0 T0 t) z z'

lemma qKernelDclamp_eq_qKernelD (D : ExactCoulombSetup σ T0 χ f) (N : ℕ)
    {s t t' : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (ht' : t' ∈ softTimeInterval T0) :
    qKernelDclamp D N s t t' = qKernelD D N s t t' := by
  funext z z'
  simp only [qKernelDclamp, qKernelD]
  rw [kpProj_of_mem hs, kpProj_of_mem ht, kpProj_of_mem ht']

lemma qKernelDclamp_continuous_joint (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) :
    Continuous (fun q : ((ℝ × ℝ) × ℝ) × (Phase × Phase) =>
      qKernelDclamp D N q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2) := by
  have hjoint := D.ops.Pkernel_joint_continuous N
  have hkp : Continuous (fun r : ℝ => kpProj 0 T0 r) := kpProj_continuous 0 T0
  have hmap : Continuous (fun q : ((ℝ × ℝ) × ℝ) × (Phase × Phase) =>
      (((kpProj 0 T0 q.1.1.1, kpProj 0 T0 q.1.2)), q.2)) := by fun_prop
  have h1 : Continuous (fun q : ((ℝ × ℝ) × ℝ) × (Phase × Phase) =>
      D.ops.Pkernel N (kpProj 0 T0 q.1.1.1) (kpProj 0 T0 q.1.2) q.2.1 q.2.2) := by
    have h := ContinuousOn.comp (s := Set.univ) hjoint hmap.continuousOn
      (fun q _ => ⟨⟨kpProj_mem D.base.hT0.le q.1.1.1,
        kpProj_mem D.base.hT0.le q.1.2⟩, Set.mem_univ _⟩)
    -- a continuous-on-univ function is continuous
    simpa only [continuousOn_univ, Function.comp_def] using h
  have hmap2 : Continuous (fun q : ((ℝ × ℝ) × ℝ) × (Phase × Phase) =>
      (((kpProj 0 T0 q.1.1.1, kpProj 0 T0 q.1.1.2)), q.2)) := by fun_prop
  have h2 : Continuous (fun q : ((ℝ × ℝ) × ℝ) × (Phase × Phase) =>
      D.ops.Pkernel N (kpProj 0 T0 q.1.1.1) (kpProj 0 T0 q.1.1.2) q.2.1 q.2.2) := by
    have h := ContinuousOn.comp (s := Set.univ) hjoint hmap2.continuousOn
      (fun q _ => ⟨⟨kpProj_mem D.base.hT0.le q.1.1.1,
        kpProj_mem D.base.hT0.le q.1.1.2⟩, Set.mem_univ _⟩)
    simpa only [continuousOn_univ, Function.comp_def] using h
  have hsub : Continuous (fun q : ((ℝ × ℝ) × ℝ) × (Phase × Phase) =>
      D.ops.Pkernel N (kpProj 0 T0 q.1.1.1) (kpProj 0 T0 q.1.2) q.2.1 q.2.2 -
        D.ops.Pkernel N (kpProj 0 T0 q.1.1.1) (kpProj 0 T0 q.1.1.2) q.2.1 q.2.2) :=
    (h1.sub h2).congr (fun q => rfl)
  simpa only [qKernelDclamp] using hsub

/-- Joint measurability of the first-variable gradient of the clamped
physical difference kernel in all five arguments. -/
lemma qKernelDclamp_gradNormKernel_measurable_param
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) :
    Measurable (fun q : ((ℝ × ℝ) × ℝ) × (Phase × Phase) =>
      gradNormKernel (qKernelDclamp D N q.1.1.1 q.1.1.2 q.1.2) q.2.1 q.2.2) := by
  let Qfam : ((ℝ × ℝ) × ℝ) → Phase → Phase → ℝ :=
    fun p z z' => qKernelDclamp D N p.1.1 p.1.2 p.2 z z'
  have hcont : Continuous (Function.uncurry (fun r : (((ℝ × ℝ) × ℝ) × Phase) =>
      fun w : Phase => Qfam r.1 w r.2)) := by
    have h := qKernelDclamp_continuous_joint D N
    have hcomp := h.comp (f := fun x : ((((ℝ × ℝ) × ℝ) × Phase) × Phase) =>
      ((x.1.1, (x.2, x.1.2)) : ((ℝ × ℝ) × ℝ) × (Phase × Phase))) (by fun_prop)
    convert hcomp using 1
    funext x
    rfl
  have hmeas := measurable_fderiv_with_param (𝕜 := ℝ) hcont
  let φ : ((ℝ × ℝ) × ℝ) × (Phase × Phase) →
      (((ℝ × ℝ) × ℝ) × Phase) × Phase :=
    fun q => ((q.1, q.2.2), q.2.1)
  have hφ : Measurable φ :=
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk
      (measurable_fst.comp measurable_snd)
  have hnorm : Measurable (fun q : ((ℝ × ℝ) × ℝ) × (Phase × Phase) =>
      ‖fderiv ℝ (fun w : Phase => Qfam q.1 w q.2.2) q.2.1‖) :=
    (hmeas.comp hφ).norm
  have hfun : (fun q : ((ℝ × ℝ) × ℝ) × (Phase × Phase) =>
      gradNormKernel (qKernelDclamp D N q.1.1.1 q.1.1.2 q.1.2) q.2.1 q.2.2) =
      fun q => ‖fderiv ℝ (fun w : Phase => Qfam q.1 w q.2.2) q.2.1‖ := by
    funext q
    rfl
  rw [hfun]
  exact hnorm

/-- On the soft time box, the gradient norm of the physical difference kernel
equals that of the clamped physical difference kernel. -/
lemma qKernelD_gradNormKernel_eq_clamp (D : ExactCoulombSetup σ T0 χ f) (N : ℕ)
    {s t t' : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (ht' : t' ∈ softTimeInterval T0) (z z' : Phase) :
    gradNormKernel (qKernelD D N s t t') z z' =
      gradNormKernel (qKernelDclamp D N s t t') z z' := by
  rw [qKernelDclamp_eq_qKernelD D N hs ht ht']

/-- The physical gradient norm on the soft time box is the restriction of a
globally measurable function (the gradient norm of `qKernelDclamp`). -/
lemma qKernelD_gradNormKernel_eq_clamp_on_soft (D : ExactCoulombSetup σ T0 χ f)
    (N : ℕ) :
    ∀ q ∈ (((softTimeInterval T0 ×ˢ softTimeInterval T0) ×ˢ softTimeInterval T0) ×ˢ
        (Set.univ : Set (Phase × Phase))),
      gradNormKernel (qKernelD D N q.1.1.1 q.1.1.2 q.1.2) q.2.1 q.2.2 =
        gradNormKernel (qKernelDclamp D N q.1.1.1 q.1.1.2 q.1.2) q.2.1 q.2.2 := by
  rintro q ⟨⟨⟨hs, ht⟩, ht'⟩, _⟩
  exact qKernelD_gradNormKernel_eq_clamp D N hs ht ht' q.2.1 q.2.2

/-! ### Canonical gradient measurability in all parameters -/

/-- Joint measurability of the first-variable gradient of `qKernel` in all
five arguments (global continuity of `qKernel` makes clamping unnecessary). -/
lemma qKernel_gradNormKernel_measurable_param
    (hb : ExactCoulombBase σ T0 χ f) (hΦ : IsSoftVlasovFrameOn T0 f Φ)
    {N : ℕ} (hN : 1 ≤ N) :
    Measurable (fun q : ((ℝ × ℝ) × ℝ) × (Phase × Phase) =>
      gradNormKernel (qKernel hb hΦ N q.1.1.1 q.1.1.2 q.1.2) q.2.1 q.2.2) := by
  let Qfam : ((ℝ × ℝ) × ℝ) → Phase → Phase → ℝ :=
    fun p z z' => qKernel hb hΦ N p.1.1 p.1.2 p.2 z z'
  have hcont : Continuous (Function.uncurry (fun r : (((ℝ × ℝ) × ℝ) × Phase) =>
      fun w : Phase => Qfam r.1 w r.2)) := by
    have h := qKernel_continuous_joint hb hΦ hN
    have hcomp := h.comp (f := fun x : ((((ℝ × ℝ) × ℝ) × Phase) × Phase) =>
      ((x.1.1, (x.2, x.1.2)) : ((ℝ × ℝ) × ℝ) × (Phase × Phase))) (by fun_prop)
    convert hcomp using 1
    funext x
    rfl
  have hmeas := measurable_fderiv_with_param (𝕜 := ℝ) hcont
  let φ : ((ℝ × ℝ) × ℝ) × (Phase × Phase) →
      (((ℝ × ℝ) × ℝ) × Phase) × Phase :=
    fun q => ((q.1, q.2.2), q.2.1)
  have hφ : Measurable φ :=
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk
      (measurable_fst.comp measurable_snd)
  have hnorm : Measurable (fun q : ((ℝ × ℝ) × ℝ) × (Phase × Phase) =>
      ‖fderiv ℝ (fun w : Phase => Qfam q.1 w q.2.2) q.2.1‖) :=
    (hmeas.comp hφ).norm
  have hfun : (fun q : ((ℝ × ℝ) × ℝ) × (Phase × Phase) =>
      gradNormKernel (qKernel hb hΦ N q.1.1.1 q.1.1.2 q.1.2) q.2.1 q.2.2) =
      fun q => ‖fderiv ℝ (fun w : Phase => Qfam q.1 w q.2.2) q.2.1‖ := by
    funext q
    rfl
  rw [hfun]
  exact hnorm

/-! ### Phase differentiability and initial-time differentiability -/

/-- First-variable derivative of the canonical difference kernel as a
continuous linear map (from `C¹` phase regularity). -/
lemma qKernel_gradNormKernel_eq_fstDeriv
    (hb : ExactCoulombBase σ T0 χ f) (hΦ : IsSoftVlasovFrameOn T0 f Φ)
    {N : ℕ} (hN : 1 ≤ N) (s t t' : ℝ) (z z' : Phase) :
    gradNormKernel (qKernel hb hΦ N s t t') z z' =
      ‖fstDeriv (qKernel hb hΦ N s t t') z z'‖ := by
  unfold gradNormKernel
  rw [fderiv_section_fst z z'
    ((qKernel_contDiff_phase hb hΦ hN s t t').differentiable one_ne_zero (z, z'))]

/-- First-variable derivative of the physical difference kernel as a
continuous linear map on the soft time box. -/
lemma qKernelD_gradNormKernel_eq_fstDeriv (D : ExactCoulombSetup σ T0 χ f) (N : ℕ)
    {s t t' : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (ht' : t' ∈ softTimeInterval T0) (z z' : Phase) :
    gradNormKernel (qKernelD D N s t t') z z' =
      ‖fstDeriv (qKernelD D N s t t') z z'‖ := by
  unfold gradNormKernel
  rw [fderiv_section_fst z z'
    ((qKernelD_contDiff_phase D hs ht ht').differentiable one_ne_zero (z, z'))]

/-- Differentiability of the canonical difference kernel in the initial time
variable within the soft time interval. -/
lemma qKernel_differentiableWithinAt_s
    (hb : ExactCoulombBase σ T0 χ f) (hΦ : IsSoftVlasovFrameOn T0 f Φ)
    {N : ℕ} (hN : 1 ≤ N) {s t t' : ℝ} (hs : s ∈ softTimeInterval T0)
    (ht : t ∈ softTimeInterval T0) (ht' : t' ∈ softTimeInterval T0) (z z' : Phase) :
    DifferentiableWithinAt ℝ (fun r : ℝ => qKernel hb hΦ N r t t' z z')
      (softTimeInterval T0) s := by
  have h1 : DifferentiableWithinAt ℝ
      (fun r : ℝ => m6CanonP hb hΦ N r t' z z') (softTimeInterval T0) s := by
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
    have hd := kp10P_hasDerivAt_s_formula (Kx := fun r z z' =>
        regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f Φ (kpProj 0 T0 r) z z')
      hK (m6TX_cont hb hΦ hN) hM t' s z z'
    have hd' := hd.hasDerivWithinAt (s := softTimeInterval T0)
    have hEq : Set.EqOn (fun r : ℝ => m6CanonP hb hΦ N r t' z z')
        (fun r : ℝ => M6.kp10P hK (m6TX hb hΦ N) r t' z z') (softTimeInterval T0) := by
      intro r _
      dsimp only [m6CanonP]
      rw [dite_eq_right hN0]
    exact (hd'.congr hEq (hEq hs)).differentiableWithinAt
  have h2 : DifferentiableWithinAt ℝ
      (fun r : ℝ => m6CanonP hb hΦ N r t z z') (softTimeInterval T0) s := by
    -- same argument with terminal time `t`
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
    have hd := kp10P_hasDerivAt_s_formula (Kx := fun r z z' =>
        regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f Φ (kpProj 0 T0 r) z z')
      hK (m6TX_cont hb hΦ hN) hM t s z z'
    have hd' := hd.hasDerivWithinAt (s := softTimeInterval T0)
    have hEq : Set.EqOn (fun r : ℝ => m6CanonP hb hΦ N r t z z')
        (fun r : ℝ => M6.kp10P hK (m6TX hb hΦ N) r t z z') (softTimeInterval T0) := by
      intro r _
      dsimp only [m6CanonP]
      rw [dite_eq_right hN0]
    exact (hd'.congr hEq (hEq hs)).differentiableWithinAt
  exact h1.sub h2

/-- Differentiability of the physical difference kernel in the initial time
variable within the soft time interval (from `Pkernel_differentiable_s`). -/
lemma qKernelD_differentiableWithinAt_s (D : ExactCoulombSetup σ T0 χ f) (N : ℕ)
    {s t t' : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (ht' : t' ∈ softTimeInterval T0) (z z' : Phase) :
    DifferentiableWithinAt ℝ (fun r : ℝ => qKernelD D N r t t' z z')
      (softTimeInterval T0) s := by
  have h1 := D.ops.Pkernel_differentiable_s N s hs t' ht' z z'
  have h2 := D.ops.Pkernel_differentiable_s N s hs t ht z z'
  have hsub : (fun r : ℝ => qKernelD D N r t t' z z') =
      (fun r : ℝ => D.ops.Pkernel N r t' z z') -
        (fun r : ℝ => D.ops.Pkernel N r t z z') := by
    funext r
    rfl
  rw [hsub]
  exact h1.sub h2

/-- Initial-time derivative of the physical difference kernel on the soft
time box (difference of the explicit record derivatives). -/
lemma qKernelD_hasDerivWithinAt_s (D : ExactCoulombSetup σ T0 χ f) {N : ℕ}
    (hN : 1 ≤ N) [IsProbabilityMeasure (vlasovMeasure f 0)] {s t t' : ℝ}
    (hs : s ∈ softTimeInterval T0)
    (ht : t ∈ softTimeInterval T0) (ht' : t' ∈ softTimeInterval T0) (z z' : Phase) :
    HasDerivWithinAt (fun r : ℝ => qKernelD D N r t t' z z')
      (ecPkernelDeriv D hN t' s z z' - ecPkernelDeriv D hN t s z z')
      (softTimeInterval T0) s := by
  have h1 := ecPkernel_hasDerivWithinAt D hN hs ht' z z'
  have h2 := ecPkernel_hasDerivWithinAt D hN hs ht z z'
  have hsub : (fun r : ℝ => qKernelD D N r t t' z z') =
      (fun r : ℝ => D.ops.Pkernel N r t' z z') -
        (fun r : ℝ => D.ops.Pkernel N r t z z') := by
    funext r
    rfl
  rw [hsub]
  exact h1.sub h2
