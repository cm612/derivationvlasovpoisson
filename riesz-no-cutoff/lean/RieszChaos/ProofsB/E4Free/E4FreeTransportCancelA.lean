module

public import RieszChaos.ProofsB.E4Free.E4FreeCompIdentity
public import RieszChaos.ProofsB.E4Inc.E4IncPhysDefs
public import RieszChaos.ProofsB.E4Inc.E4QuadBlock
public import RieszChaos.ProofsB.E4Inc.E4IncPhysicalKernelFacts
public import RieszChaos.ProofsB.E4Inc.E4IncIncrementDecompBase
public import RieszChaos.ProofsB.ECSelfZero
public import RieszChaos.ProofsB.M2TruncatedQuadraticPiece

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.E4Inc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.M6
open RieszChaos.ProofsB.E3

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

/-- Time derivative of a `C¹` map along a fixed-time slice. -/
lemma slice_time_deriv_eq_soft {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {T0 : ℝ} (hT0 : 0 < T0)
    {F : ℝ × X → Y} (hF : ContDiffOn ℝ 1 F (softTimeInterval T0 ×ˢ (Set.univ : Set X)))
    {s : ℝ} (hs : s ∈ softTimeInterval T0) (x : X) :
    fderivWithin ℝ (fun r : ℝ => F (r, x)) (softTimeInterval T0) s 1 =
      fderivWithin ℝ F (softTimeInterval T0 ×ˢ (Set.univ : Set X)) (s, x) (1, 0) := by
  have hF' : HasFDerivWithinAt F
      (fderivWithin ℝ F (softTimeInterval T0 ×ˢ (Set.univ : Set X)) (s, x))
      (softTimeInterval T0 ×ˢ (Set.univ : Set X)) (s, x) :=
    ((hF.differentiableOn one_ne_zero) (s, x) ⟨hs, mem_univ x⟩).hasFDerivWithinAt
  have hg : HasDerivWithinAt (fun r : ℝ => (r, x)) ((1 : ℝ), (0 : X))
      (softTimeInterval T0) s :=
    (hasDerivWithinAt_id s _).prodMk (hasDerivWithinAt_const s _ x)
  have hmaps : MapsTo (fun r : ℝ => (r, x)) (softTimeInterval T0)
      (softTimeInterval T0 ×ˢ (Set.univ : Set X)) :=
    fun r hr => ⟨hr, mem_univ _⟩
  have hcomp := hF'.comp_hasDerivWithinAt s hg hmaps
  have hU : UniqueDiffWithinAt ℝ (softTimeInterval T0) s :=
    (uniqueDiffOn_Icc hT0) s hs
  exact hcomp.derivWithin hU

/-- Space derivative of a `C¹` map along a fixed-time slice. -/
lemma slice_space_deriv_eq_soft {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {T0 : ℝ} (hT0 : 0 < T0)
    {F : ℝ × X → Y} (hF : ContDiffOn ℝ 1 F (softTimeInterval T0 ×ˢ (Set.univ : Set X)))
    {s : ℝ} (hs : s ∈ softTimeInterval T0) (x c : X) :
    fderiv ℝ (fun w : X => F (s, w)) x c =
      fderivWithin ℝ F (softTimeInterval T0 ×ˢ (Set.univ : Set X)) (s, x) (0, c) := by
  have hF' : HasFDerivWithinAt F
      (fderivWithin ℝ F (softTimeInterval T0 ×ˢ (Set.univ : Set X)) (s, x))
      (softTimeInterval T0 ×ˢ (Set.univ : Set X)) (s, x) :=
    ((hF.differentiableOn one_ne_zero) (s, x) ⟨hs, mem_univ x⟩).hasFDerivWithinAt
  have hg : HasFDerivWithinAt (fun w : X => (s, w))
      ((0 : X →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ X)) univ x :=
    ((hasFDerivAt_const s x).prodMk (hasFDerivAt_id x)).hasFDerivWithinAt
  have hmaps : MapsTo (fun w : X => (s, w)) univ
      (softTimeInterval T0 ×ˢ (Set.univ : Set X)) :=
    fun w _ => ⟨hs, mem_univ _⟩
  have hcomp := hF'.comp x hg hmaps
  have hcomp' : HasFDerivAt (fun w : X => F (s, w))
      ((fderivWithin ℝ F (softTimeInterval T0 ×ˢ (Set.univ : Set X)) (s, x)).comp
        ((0 : X →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ X))) x :=
    hasFDerivWithinAt_univ.mp hcomp
  rw [hcomp'.fderiv]
  simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]

/-- Value form of the time derivative of the backward characteristic on the
soft time interval. -/
lemma backwardCharacteristic_deriv_value_soft
    (D : ExactCoulombSetup σ T0 χ f) {s : ℝ} (hs : s ∈ softTimeInterval T0) (z : Phase) :
    fderivWithin ℝ (fun p : ℝ × Phase => D.Φ 0 p.1 p.2)
        (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) (s, z) (1, 0) =
      - fderiv ℝ (fun w : Phase => D.Φ 0 s w) z (vlasovField 2 f s z) := by
  have hT0 : 0 < T0 := D.base.hT0
  let F : ℝ × Phase → Phase := fun p => D.Φ 0 p.1 p.2
  have hF : ContDiffOn ℝ 1 F (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) :=
    D.frame.contDiffOn_backward
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, hT0.le⟩
  have hFd : HasFDerivWithinAt F
      (fderivWithin ℝ F (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) (s, z))
      (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) (s, z) :=
    ((hF.differentiableOn one_ne_zero) (s, z) ⟨hs, mem_univ z⟩).hasFDerivWithinAt
  -- the curve `r ↦ (r, Φ r s z)` has derivative `(1, vlasovField_s z)`
  have hβ : HasDerivWithinAt (fun r : ℝ => (r, D.Φ r s z))
      ((1 : ℝ), vlasovField 2 f s z) (softTimeInterval T0) s := by
    have h1 : HasDerivWithinAt (fun r : ℝ => r) (1 : ℝ) (softTimeInterval T0) s :=
      (hasDerivAt_id' s).hasDerivWithinAt
    have h2 : HasDerivWithinAt (fun r : ℝ => D.Φ r s z) (vlasovField 2 f s z)
        (softTimeInterval T0) s := by
      have hd := D.frame.deriv s hs s hs z
      simpa [D.frame.identity s hs z] using hd
    exact h1.prodMk h2
  have hmaps : MapsTo (fun r : ℝ => (r, D.Φ r s z)) (softTimeInterval T0)
      (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) :=
    fun r hr => ⟨hr, mem_univ _⟩
  have hcomp := hFd.comp_hasDerivWithinAt_of_eq s hβ hmaps
    (by simp [D.frame.identity s hs z])
  -- the composition `Φ 0 r (Φ r s z)` is constant
  have hconst : HasDerivWithinAt (F ∘ fun r : ℝ => (r, D.Φ r s z)) (0 : Phase)
      (softTimeInterval T0) s := by
    have h : HasDerivWithinAt (fun _ : ℝ => D.Φ 0 s z) (0 : Phase)
        (softTimeInterval T0) s := hasDerivWithinAt_const _ _ _
    refine h.congr_of_mem (fun r hr => ?_) hs
    exact D.frame.composition 0 h0 r hr s hs z
  have hU : UniqueDiffWithinAt ℝ (softTimeInterval T0) s := (uniqueDiffOn_Icc hT0) s hs
  have hzero : fderivWithin ℝ F (softTimeInterval T0 ×ˢ (Set.univ : Set Phase))
      (s, z) ((1 : ℝ), vlasovField 2 f s z) = 0 := by
    have hc := hcomp.derivWithin hU
    have h0' := hconst.derivWithin hU
    exact hc.symm.trans h0'
  -- split the linear map into time and space components
  have hlin : fderivWithin ℝ F (softTimeInterval T0 ×ˢ (Set.univ : Set Phase))
      (s, z) ((1 : ℝ), vlasovField 2 f s z) =
      fderivWithin ℝ F (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) (s, z) (1, 0) +
        fderivWithin ℝ F (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) (s, z)
          (0, vlasovField 2 f s z) := by
    rw [← map_add]
    congr 1
    ext <;> simp
  have hspace : fderivWithin ℝ F (softTimeInterval T0 ×ˢ (Set.univ : Set Phase))
      (s, z) (0, vlasovField 2 f s z) =
      fderiv ℝ (fun w : Phase => D.Φ 0 s w) z (vlasovField 2 f s z) := by
    simpa [F] using (slice_space_deriv_eq_soft (T0 := T0) hT0 hF hs z
      (vlasovField 2 f s z)).symm
  rw [hlin, hspace] at hzero
  exact eq_neg_of_add_eq_zero_left hzero

end RieszChaos.ProofsB.E4Inc

namespace RieszChaos.ProofsB.E4Inc

open RieszChaos.ProofsB.E3

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

/-- Symmetry of the canonical `Pkernel` difference kernel. -/
lemma qKernelD_symm_e4
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ}
    {s t t' : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (ht' : t' ∈ softTimeInterval T0) (z z' : Phase) :
    qKernelD D N s t t' z z' = qKernelD D N s t t' z' z := by
  unfold qKernelD
  rw [D.ops.Pkernel_symmetric N s hs t' ht' z z',
    D.ops.Pkernel_symmetric N s hs t ht z z']

/-- Pulling back the physical regularised linearised kernel at time `s`
gives the canonical pulled-back kernel. -/
lemma regularisedLinearisedKernel_eq_pulledBack_e4
    (D : ExactCoulombSetup σ T0 χ f) {R s : ℝ} (hs : s ∈ softTimeInterval T0)
    (z z' : Phase) :
    regularisedLinearisedKernel 2 χ R f s z z' =
      regularisedPulledBackKernel 2 χ R f D.Φ s (D.Φ 0 s z) (D.Φ 0 s z') := by
  unfold regularisedPulledBackKernel
  rw [phi_forward_phi_backward D hs z, phi_forward_phi_backward D hs z']

/-- **Pullback identity for the symmetrised composition kernel.**  In the
canonical frame, `physIncCompKernel` at cutoff `R` is the sum of the two
compositions with `qKernelD`, evaluated at the backward characteristics. -/
theorem physIncCompKernel_eq_canon
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {s t t' : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (ht' : t' ∈ softTimeInterval T0) (z z' : Phase) :
    physIncCompKernel D N s t t' (softCutoffScale σ N) z z' =
      kernelComposition (vlasovMeasure f 0)
          (qKernelD D N s t t')
          (fun z z' => regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s z z')
          (D.Φ 0 s z) (D.Φ 0 s z') +
        kernelComposition (vlasovMeasure f 0)
          (transposedKernel (fun z z' =>
            regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s z z'))
          (qKernelD D N s t t') (D.Φ 0 s z) (D.Φ 0 s z') := by
  classical
  let μ0 := vlasovMeasure f 0
  let Qc : Phase → Phase → ℝ := qKernelD D N s t t'
  let Ks : Phase → Phase → ℝ := fun z z' =>
    regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s z z'
  let Qp : Phase → Phase → ℝ := physIncrementKernel D N s t t'
  let Tp : Phase → Phase → ℝ :=
    regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s
  -- bounds and measurability
  have hKm1 : Measurable (Function.uncurry (D.ops.Pkernel N s t')) :=
    (D.ops.Pkernel_phase_contDiff N s hs t' ht').continuous.measurable
  have hKm2 : Measurable (Function.uncurry (D.ops.Pkernel N s t)) :=
    (D.ops.Pkernel_phase_contDiff N s hs t ht).continuous.measurable
  have hQc_meas : Measurable (Function.uncurry Qc) := by
    have h := hKm1.sub hKm2
    convert h using 1
    funext p; rfl
  have hQt_meas : Measurable (Function.uncurry (transposedKernel Qc)) :=
    measurable_uncurry_transposed hQc_meas
  have hKs_meas : Measurable (Function.uncurry Ks) := by
    have hf : SoftProfileCoulomb T0 f := D.base.limiting
    have hT0 : 0 < T0 := D.base.hT0
    have hχ : SmoothCutoff χ := D.base.cutoff
    have hd0 : 0 < softCutoffScale σ N := softCutoffScale_pos (by omega)
    exact m14_reg_pulled_measurable hf (ec_frameFields D) hT0 hχ hd0 hs
  have hKst_meas : Measurable (Function.uncurry (transposedKernel Ks)) :=
    measurable_uncurry_transposed hKs_meas
  obtain ⟨CP, hCP0, hCP⟩ := D.ops.Pkernel_bounded
  have hd0 : 0 < softCutoffScale σ N := softCutoffScale_pos (by omega)
  let Md : ℝ := 2 * (CP / softCutoffScale σ N)
  have hMd0 : 0 ≤ Md := by
    dsimp [Md]; exact mul_nonneg (by norm_num) (div_nonneg hCP0 hd0.le)
  have hQc_abs : ∀ z z', |Qc z z'| ≤ Md := by
    intro a b
    have h1 := hCP N hN s hs t' ht' a b
    have h2 := hCP N hN s hs t ht a b
    have htri := abs_sub (D.ops.Pkernel N s t' a b) (D.ops.Pkernel N s t a b)
    dsimp [Qc, qKernelD, Md]
    have hd1 : CP / softCutoffScale σ N = CP * (softCutoffScale σ N)⁻¹ := rfl
    rw [hd1] at h1 h2
    have hmd_eq : 2 * (CP * (softCutoffScale σ N)⁻¹) =
        CP * (softCutoffScale σ N)⁻¹ + CP * (softCutoffScale σ N)⁻¹ := by ring
    linarith [htri, h1, h2, hmd_eq, abs_nonneg (D.ops.Pkernel N s t' a b),
      abs_nonneg (D.ops.Pkernel N s t a b)]
  obtain ⟨Ms, hMs0, hMsb⟩ := ec_regPulled_bound D (by omega : 0 < N)
  have hKs_abs : ∀ z z', |Ks z z'| ≤ Ms := fun a b => hMsb s hs a b
  -- pull back both composition terms
  have hpull1 := kernelComposition_pullback (D := D) (f := f) hs
    (P := transposedKernel Qc) (Q := Ks) hQt_meas hKs_meas hMd0 hMs0
    (fun a b => hQc_abs b a) hKs_abs z z'
  have hpull2 := kernelComposition_pullback (D := D) (f := f) hs
    (P := transposedKernel Ks) (Q := Qc) hKst_meas hQc_meas hMs0 hMd0
    (fun a b => hKs_abs b a) hQc_abs z z'
  -- identify the physical kernels with the pullbacks
  have hQp_fun : (fun a b : Phase => Qc (D.Φ 0 s a) (D.Φ 0 s b)) = Qp := by
    funext a b; rfl
  have hQt_fun : (fun a b : Phase =>
      transposedKernel Qc (D.Φ 0 s a) (D.Φ 0 s b)) = transposedKernel Qp := by
    funext a b; rfl
  have hTp_fun : (fun a b : Phase => Ks (D.Φ 0 s a) (D.Φ 0 s b)) = Tp := by
    funext a b
    simpa only [Ks, Tp] using
      (regularisedLinearisedKernel_eq_pulledBack_e4 (R := softCutoffScale σ N) D hs a b).symm
  have hTt_fun : (fun a b : Phase =>
      transposedKernel Ks (D.Φ 0 s a) (D.Φ 0 s b)) = transposedKernel Tp := by
    funext a b
    simpa only [Ks, Tp, transposedKernel] using
      (regularisedLinearisedKernel_eq_pulledBack_e4 (R := softCutoffScale σ N) D hs b a).symm
  -- first composition
  have h1 : kernelComposition (vlasovMeasure f s)
      (transposedKernel Qp) Tp z z' =
      kernelComposition μ0 (transposedKernel Qc) Ks (D.Φ 0 s z) (D.Φ 0 s z') := by
    have hP : (fun a b : Phase => transposedKernel Qc (D.Φ 0 s a) (D.Φ 0 s b)) =
        transposedKernel Qp := hQt_fun
    have hQ : (fun a b : Phase => Ks (D.Φ 0 s a) (D.Φ 0 s b)) = Tp := hTp_fun
    rw [← hP, ← hQ]
    exact hpull1
  have h2 : kernelComposition (vlasovMeasure f s)
      (transposedKernel Tp) Qp z z' =
      kernelComposition μ0 (transposedKernel Ks) Qc (D.Φ 0 s z) (D.Φ 0 s z') := by
    have hP : (fun a b : Phase =>
        transposedKernel Ks (D.Φ 0 s a) (D.Φ 0 s b)) = transposedKernel Tp := hTt_fun
    have hQ : (fun a b : Phase => Qc (D.Φ 0 s a) (D.Φ 0 s b)) = Qp := hQp_fun
    rw [← hP, ← hQ]
    exact hpull2
  -- replace `transposedKernel Qc` by `Qc` using symmetry
  have hsymm : ∀ a b, transposedKernel Qc a b = Qc a b := by
    intro a b
    exact qKernelD_symm_e4 D hs ht ht' b a
  have hcomp_symm : kernelComposition μ0 (transposedKernel Qc) Ks
      (D.Φ 0 s z) (D.Φ 0 s z') =
      kernelComposition μ0 Qc Ks (D.Φ 0 s z) (D.Φ 0 s z') := by
    unfold kernelComposition
    apply integral_congr_ae
    filter_upwards with w
    rw [hsymm (D.Φ 0 s z) w]
  change kernelComposition (vlasovMeasure f s) (transposedKernel Qp) Tp z z' +
      kernelComposition (vlasovMeasure f s) (transposedKernel Tp) Qp z z' = _
  rw [h1, h2, hcomp_symm]

end RieszChaos.ProofsB.E4Inc
