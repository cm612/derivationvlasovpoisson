module

public import RieszChaos.ProofsB.E4Free.E4FreeTransportCancel
public import RieszChaos.ProofsB.E4Free.E4FreeTimePhys
public import RieszChaos.ProofsB.E4Inc.E4TripleProjection
public import RieszChaos.ProofsB.E4Inc.E4QuadBlock
public import RieszChaos.ProofsB.E4Inc.E4IncPhysFinal
public import RieszChaos.ProofsB.E4Inc.E4IncForceSplit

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

/-- Derivative in the initial time of the physical increment kernel at the
starting time `s`, written as the canonical initial-time derivative plus the
canonical phase derivative along the moving backward characteristic. -/
private lemma derivWithin_physIncrementKernel_e4
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {T s t t' : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (ht : t ∈ Set.Icc s T)
    (ht' : t' ∈ Set.Icc t T) (z z' : Phase) :
    derivWithin (fun r : ℝ =>
        exactCoulombPhysicalKernel D N t' r z z' -
          exactCoulombPhysicalKernel D N t r z z')
        (softTimeInterval T) s =
      (ecPkernelDeriv D hN t' s (D.Φ 0 s z) (D.Φ 0 s z') -
          ecPkernelDeriv D hN t s (D.Φ 0 s z) (D.Φ 0 s z')) +
        (fderiv ℝ (fun p : Phase × Phase => qKernelD D N s t t' p.1 p.2)
          (D.Φ 0 s z, D.Φ 0 s z'))
          ((fderivWithin ℝ (fun r : ℝ => D.Φ 0 r z) (softTimeInterval T0) s) 1,
           (fderivWithin ℝ (fun r : ℝ => D.Φ 0 r z') (softTimeInterval T0) s) 1) := by
  have hsub : softTimeInterval T ⊆ softTimeInterval T0 := by
    intro r hr
    exact ⟨hr.1, le_trans hr.2 hT⟩
  have hs0 : s ∈ softTimeInterval T0 := hsub hs
  have ht0 : t ∈ softTimeInterval T0 :=
    ⟨le_trans hs.1 ht.1, le_trans ht.2 hT⟩
  have ht0' : t' ∈ softTimeInterval T0 :=
    ⟨le_trans (le_trans hs.1 ht.1) ht'.1, le_trans ht'.2 hT⟩
  have h1 := (hasDerivWithinAt_physKernel_e4 D hN ht0' hs0 z z').mono hsub
  have h2 := (hasDerivWithinAt_physKernel_e4 D hN ht0 hs0 z z').mono hsub
  have hdiff := h1.sub h2
  have hU : UniqueDiffWithinAt ℝ (softTimeInterval T) s :=
    (uniqueDiffOn_Icc hTpos) s hs
  let W : Phase × Phase :=
    ((fderivWithin ℝ (fun r : ℝ => D.Φ 0 r z) (softTimeInterval T0) s) 1,
     (fderivWithin ℝ (fun r : ℝ => D.Φ 0 r z') (softTimeInterval T0) s) 1)
  have hD1 : DifferentiableAt ℝ
      (fun p : Phase × Phase => D.ops.Pkernel N s t' p.1 p.2)
      (D.Φ 0 s z, D.Φ 0 s z') :=
    ((D.ops.Pkernel_phase_contDiff N s hs0 t' ht0').differentiable one_ne_zero) _
  have hD2 : DifferentiableAt ℝ
      (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2)
      (D.Φ 0 s z, D.Φ 0 s z') :=
    ((D.ops.Pkernel_phase_contDiff N s hs0 t ht0).differentiable one_ne_zero) _
  have hfdsub := fderiv_sub hD1 hD2
  have hfun : (fun p : Phase × Phase => D.ops.Pkernel N s t' p.1 p.2 -
        D.ops.Pkernel N s t p.1 p.2) =
      fun p : Phase × Phase => qKernelD D N s t t' p.1 p.2 := by
    funext p
    rfl
  have hfdsub' : fderiv ℝ
        (fun p : Phase × Phase => qKernelD D N s t t' p.1 p.2)
        (D.Φ 0 s z, D.Φ 0 s z') =
      fderiv ℝ (fun p : Phase × Phase => D.ops.Pkernel N s t' p.1 p.2)
        (D.Φ 0 s z, D.Φ 0 s z') -
      fderiv ℝ (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2)
        (D.Φ 0 s z, D.Φ 0 s z') := by
    have hPi : (fun p : Phase × Phase => qKernelD D N s t t' p.1 p.2) =
        ((fun p : Phase × Phase => D.ops.Pkernel N s t' p.1 p.2) -
         fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2) := by
      funext p
      rfl
    rw [hPi]
    exact hfdsub
  have hfd_eval : (fderiv ℝ
        (fun p : Phase × Phase => qKernelD D N s t t' p.1 p.2)
        (D.Φ 0 s z, D.Φ 0 s z')) W =
      (fderiv ℝ (fun p : Phase × Phase => D.ops.Pkernel N s t' p.1 p.2)
        (D.Φ 0 s z, D.Φ 0 s z')) W -
      (fderiv ℝ (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2)
        (D.Φ 0 s z, D.Φ 0 s z')) W := by
    rw [hfdsub']
    rfl
  have hEqFun : ((fun r : ℝ => exactCoulombPhysicalKernel D N t' r z z') -
        fun r : ℝ => exactCoulombPhysicalKernel D N t r z z') =
      (fun r : ℝ => exactCoulombPhysicalKernel D N t' r z z' -
        exactCoulombPhysicalKernel D N t r z z') := rfl
  have hderiv_raw := hdiff.derivWithin hU
  rw [hEqFun] at hderiv_raw
  have hderiv : derivWithin (fun r : ℝ =>
        exactCoulombPhysicalKernel D N t' r z z' -
          exactCoulombPhysicalKernel D N t r z z')
        (softTimeInterval T) s =
      ((ecPkernelDeriv D hN t' s (D.Φ 0 s z) (D.Φ 0 s z') +
          (fderiv ℝ (fun p : Phase × Phase => D.ops.Pkernel N s t' p.1 p.2)
            (D.Φ 0 s z, D.Φ 0 s z')) W) -
        (ecPkernelDeriv D hN t s (D.Φ 0 s z) (D.Φ 0 s z') +
          (fderiv ℝ (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2)
            (D.Φ 0 s z, D.Φ 0 s z')) W)) := by
    simpa only [W] using hderiv_raw
  calc derivWithin (fun r : ℝ =>
        exactCoulombPhysicalKernel D N t' r z z' -
          exactCoulombPhysicalKernel D N t r z z')
        (softTimeInterval T) s
      = ((ecPkernelDeriv D hN t' s (D.Φ 0 s z) (D.Φ 0 s z') +
          (fderiv ℝ (fun p : Phase × Phase => D.ops.Pkernel N s t' p.1 p.2)
            (D.Φ 0 s z, D.Φ 0 s z')) W) -
        (ecPkernelDeriv D hN t s (D.Φ 0 s z) (D.Φ 0 s z') +
          (fderiv ℝ (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2)
            (D.Φ 0 s z, D.Φ 0 s z')) W)) := hderiv
    _ = (ecPkernelDeriv D hN t' s (D.Φ 0 s z) (D.Φ 0 s z') -
          ecPkernelDeriv D hN t s (D.Φ 0 s z) (D.Φ 0 s z')) +
        ((fderiv ℝ (fun p : Phase × Phase => D.ops.Pkernel N s t' p.1 p.2)
            (D.Φ 0 s z, D.Φ 0 s z')) W -
          (fderiv ℝ (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2)
            (D.Φ 0 s z, D.Φ 0 s z')) W) := by ring
    _ = (ecPkernelDeriv D hN t' s (D.Φ 0 s z) (D.Φ 0 s z') -
          ecPkernelDeriv D hN t s (D.Φ 0 s z) (D.Φ 0 s z')) +
        (fderiv ℝ (fun p : Phase × Phase => qKernelD D N s t t' p.1 p.2)
          (D.Φ 0 s z, D.Φ 0 s z')) W := by
        rw [hfd_eval]

/-- First position derivative of the physical increment kernel through the
canonical difference kernel. -/
private lemma pairKernelPositionDerivFirst_phys_eq_e4
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {s t t' : ℝ} (hs0 : s ∈ softTimeInterval T0)
    (ht0 : t ∈ softTimeInterval T0) (ht0' : t' ∈ softTimeInterval T0)
    (z z' : Phase) (w : Pos) :
    pairKernelPositionDerivFirst (physIncrementKernel D N s t t') z z' w =
      (fderiv ℝ (fun p : Phase × Phase => qKernelD D N s t t' p.1 p.2)
        (D.Φ 0 s z, D.Φ 0 s z'))
        ((fderiv ℝ (fun x : Phase => D.Φ 0 s x) z) (phasePositionTangent w),
         (0 : Phase)) := by
  unfold pairKernelPositionDerivFirst
  rw [fderiv_physIncrementKernel_apply_e4 D hN hs0 ht0 ht0' z z'
    (phasePositionTangent w) (0 : Phase)]
  simp only [map_zero]

/-- Second position derivative of the physical increment kernel through the
canonical difference kernel. -/
private lemma pairKernelPositionDerivSecond_phys_eq_e4
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {s t t' : ℝ} (hs0 : s ∈ softTimeInterval T0)
    (ht0 : t ∈ softTimeInterval T0) (ht0' : t' ∈ softTimeInterval T0)
    (z z' : Phase) (w : Pos) :
    pairKernelPositionDerivSecond (physIncrementKernel D N s t t') z z' w =
      (fderiv ℝ (fun p : Phase × Phase => qKernelD D N s t t' p.1 p.2)
        (D.Φ 0 s z, D.Φ 0 s z'))
        ((0 : Phase),
         (fderiv ℝ (fun x : Phase => D.Φ 0 s x) z') (phasePositionTangent w)) := by
  unfold pairKernelPositionDerivSecond
  rw [fderiv_physIncrementKernel_apply_e4 D hN hs0 ht0 ht0' z z'
    (0 : Phase) (phasePositionTangent w)]
  simp only [map_zero]

/-- Pointwise identity for one pair term of the free-transport increment:
the flow derivative plus the two position derivatives equal the canonical
composition kernel minus the two velocity-gradient terms with the full
Riesz field. -/
private lemma freeTransport_summand_eq
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {T s t t' : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (ht : t ∈ Set.Icc s T)
    (ht' : t' ∈ Set.Icc t T) (z z' : Phase) :
    derivWithin (fun r : ℝ =>
        exactCoulombPhysicalKernel D N t' r z z' -
          exactCoulombPhysicalKernel D N t r z z')
        (softTimeInterval T) s +
      pairKernelPositionDerivFirst (physIncrementKernel D N s t t')
        z z' (velocity z) +
      pairKernelPositionDerivSecond (physIncrementKernel D N s t t')
        z z' (velocity z') =
      physIncCompKernel D N s t t' (softCutoffScale σ N) z z' -
        (inner ℝ (beG (physIncrementKernel D N s t t') z z')
            (rieszField 2 f s (position z)) +
          inner ℝ (beG (physIncrementKernel D N s t t') z' z)
            (rieszField 2 f s (position z'))) := by
  let Q : Phase → Phase → ℝ := physIncrementKernel D N s t t'
  let φ : Phase → Phase := fun w => D.Φ 0 s w
  let dφ : Phase → Phase →L[ℝ] Phase := fun w => fderiv ℝ φ w
  let Dq : Phase × Phase →L[ℝ] ℝ :=
    fderiv ℝ (fun p : Phase × Phase => qKernelD D N s t t' p.1 p.2)
      (φ z, φ z')
  let Wz : Phase :=
    (fderivWithin ℝ (fun r : ℝ => D.Φ 0 r z) (softTimeInterval T0) s) 1
  let Wz' : Phase :=
    (fderivWithin ℝ (fun r : ℝ => D.Φ 0 r z') (softTimeInterval T0) s) 1
  have hsub : softTimeInterval T ⊆ softTimeInterval T0 := by
    intro r hr
    exact ⟨hr.1, le_trans hr.2 hT⟩
  have hs0 : s ∈ softTimeInterval T0 := hsub hs
  have ht0 : t ∈ softTimeInterval T0 :=
    ⟨le_trans hs.1 ht.1, le_trans ht.2 hT⟩
  have ht0' : t' ∈ softTimeInterval T0 :=
    ⟨le_trans (le_trans hs.1 ht.1) ht'.1, le_trans ht'.2 hT⟩
  have hder := derivWithin_physIncrementKernel_e4 D hN hTpos hT hs ht ht' z z'
  have hpos1 := pairKernelPositionDerivFirst_phys_eq_e4 D hN hs0 ht0 ht0'
    z z' (velocity z)
  have hpos2 := pairKernelPositionDerivSecond_phys_eq_e4 D hN hs0 ht0 ht0'
    z z' (velocity z')
  have hslice_z := slice_time_deriv_eq_soft (T0 := T0) D.base.hT0
    (F := fun p : ℝ × Phase => D.Φ 0 p.1 p.2) D.frame.contDiffOn_backward hs0 z
  have hslice_z' := slice_time_deriv_eq_soft (T0 := T0) D.base.hT0
    (F := fun p : ℝ × Phase => D.Φ 0 p.1 p.2) D.frame.contDiffOn_backward hs0 z'
  have hWz : Wz = - dφ z (vlasovField 2 f s z) := by
    dsimp [Wz, dφ, φ]
    rw [hslice_z]
    exact backwardCharacteristic_deriv_value_soft D hs0 z
  have hWz' : Wz' = - dφ z' (vlasovField 2 f s z') := by
    dsimp [Wz', dφ, φ]
    rw [hslice_z']
    exact backwardCharacteristic_deriv_value_soft D hs0 z'
  let Az : Phase := dφ z (phasePositionTangent (velocity z))
  let Az' : Phase := dφ z' (phasePositionTangent (velocity z'))
  let Bz : Phase := dφ z (phaseVelocityTangent (rieszField 2 f s (position z)))
  let Bz' : Phase :=
    dφ z' (phaseVelocityTangent (rieszField 2 f s (position z')))
  have hvz : vlasovField 2 f s z =
      phasePositionTangent (velocity z) +
        phaseVelocityTangent (rieszField 2 f s (position z)) := by
    unfold vlasovField phasePositionTangent phaseVelocityTangent
    ext <;> simp
  have hvz' : vlasovField 2 f s z' =
      phasePositionTangent (velocity z') +
        phaseVelocityTangent (rieszField 2 f s (position z')) := by
    unfold vlasovField phasePositionTangent phaseVelocityTangent
    ext <;> simp
  have hAzBz : dφ z (vlasovField 2 f s z) = Az + Bz := by
    rw [hvz]
    dsimp [Az, Bz]
    rw [map_add]
  have hAzBz' : dφ z' (vlasovField 2 f s z') = Az' + Bz' := by
    rw [hvz']
    dsimp [Az', Bz']
    rw [map_add]
  have hWz_pair : (Wz, Wz') = (-(Az + Bz), -(Az' + Bz')) := by
    apply Prod.ext
    · rw [hWz, hAzBz]
    · rw [hWz', hAzBz']
  have hder' : derivWithin (fun r : ℝ =>
        exactCoulombPhysicalKernel D N t' r z z' -
          exactCoulombPhysicalKernel D N t r z z')
        (softTimeInterval T) s =
      (ecPkernelDeriv D hN t' s (φ z) (φ z') -
          ecPkernelDeriv D hN t s (φ z) (φ z')) +
        Dq (-(Az + Bz), -(Az' + Bz')) := by
    dsimp [Dq, φ] at hWz_pair ⊢
    rw [hder, hWz_pair]
  have hpos1' : pairKernelPositionDerivFirst Q z z' (velocity z) = Dq (Az, 0) := by
    dsimp [Q, Dq, Az, dφ, φ]
    exact hpos1
  have hpos2' : pairKernelPositionDerivSecond Q z z' (velocity z') = Dq (0, Az') := by
    dsimp [Q, Dq, Az', dφ, φ]
    exact hpos2
  have hlin : Dq (-(Az + Bz), -(Az' + Bz')) + Dq (Az, 0) + Dq (0, Az') =
      Dq (-Bz, -Bz') := by
    rw [← Dq.map_add, ← Dq.map_add]
    congr 1
    ext <;> simp <;> abel
  have hBchain : Dq (-Bz, -Bz') =
      fderiv ℝ (fun p : Phase × Phase => Q p.1 p.2) (z, z')
        (-(phaseVelocityTangent (rieszField 2 f s (position z))),
         -(phaseVelocityTangent (rieszField 2 f s (position z')))) := by
    have hchain := fderiv_physIncrementKernel_apply_e4 D hN hs0 ht0 ht0'
      z z'
      (-(phaseVelocityTangent (rieszField 2 f s (position z))))
      (-(phaseVelocityTangent (rieszField 2 f s (position z'))))
    have hp : ((fderiv ℝ (fun x : Phase => D.Φ 0 s x) z)
          (-(phaseVelocityTangent (rieszField 2 f s (position z)))),
        (fderiv ℝ (fun x : Phase => D.Φ 0 s x) z')
          (-(phaseVelocityTangent (rieszField 2 f s (position z'))))) =
        (-Bz, -Bz') := by
      simp only [Bz, Bz', dφ, φ, map_neg]
    rw [← hp]
    exact hchain.symm
  have hFQ : fderiv ℝ (fun p : Phase × Phase => Q p.1 p.2) (z, z')
        (-(phaseVelocityTangent (rieszField 2 f s (position z))),
         -(phaseVelocityTangent (rieszField 2 f s (position z')))) =
      -(pairKernelVelocityDerivFirst Q z z' (rieszField 2 f s (position z)) +
        pairKernelVelocityDerivSecond Q z z' (rieszField 2 f s (position z'))) := by
    have harg : (-(phaseVelocityTangent (rieszField 2 f s (position z))),
          -(phaseVelocityTangent (rieszField 2 f s (position z')))) =
        -((phaseVelocityTangent (rieszField 2 f s (position z)), (0 : Phase)) +
          ((0 : Phase), phaseVelocityTangent (rieszField 2 f s (position z')))) := by
      ext <;> simp
    rw [harg, map_neg, map_add]
    rfl
  have hQdiff : Differentiable ℝ (fun p : Phase × Phase => Q p.1 p.2) :=
    (physIncrementKernel_contDiff D hs0 ht0 ht0').differentiable one_ne_zero
  have hQsym : ∀ z z', Q z z' = Q z' z :=
    fun z z' => physIncrementKernel_symm D N hs0 ht0 ht0' z z'
  have hinner1 := pairKernelVelocityDerivFirst_eq_inner_beG hQdiff z z'
    (rieszField 2 f s (position z))
  have hinner2' := pairKernelVelocityDerivSecond_eq_first_of_symm (P := Q) hQsym
    (z := z) (z' := z') (w := rieszField 2 f s (position z'))
    (hQdiff (z', z))
  have hinner2 := pairKernelVelocityDerivFirst_eq_inner_beG hQdiff z' z
    (rieszField 2 f s (position z'))
  have hcomp := physIncCompKernel_eq_deriv_sub D hN hs0 ht0 ht0' z z'
  calc derivWithin (fun r : ℝ =>
        exactCoulombPhysicalKernel D N t' r z z' -
          exactCoulombPhysicalKernel D N t r z z')
        (softTimeInterval T) s +
      pairKernelPositionDerivFirst Q z z' (velocity z) +
      pairKernelPositionDerivSecond Q z z' (velocity z')
      = ((ecPkernelDeriv D hN t' s (φ z) (φ z') -
          ecPkernelDeriv D hN t s (φ z) (φ z')) +
          Dq (-(Az + Bz), -(Az' + Bz'))) + Dq (Az, 0) + Dq (0, Az') := by
        rw [hder', hpos1', hpos2']
    _ = (ecPkernelDeriv D hN t' s (φ z) (φ z') -
          ecPkernelDeriv D hN t s (φ z) (φ z')) + Dq (-Bz, -Bz') := by
        have hassoc : (ecPkernelDeriv D hN t' s (φ z) (φ z') -
            ecPkernelDeriv D hN t s (φ z) (φ z')) +
            Dq (-(Az + Bz), -(Az' + Bz')) + Dq (Az, 0) + Dq (0, Az') =
            (ecPkernelDeriv D hN t' s (φ z) (φ z') -
            ecPkernelDeriv D hN t s (φ z) (φ z')) +
            (Dq (-(Az + Bz), -(Az' + Bz')) + Dq (Az, 0) + Dq (0, Az')) := by
          ring
        rw [hassoc, hlin]
    _ = (ecPkernelDeriv D hN t' s (φ z) (φ z') -
          ecPkernelDeriv D hN t s (φ z) (φ z')) -
        (pairKernelVelocityDerivFirst Q z z' (rieszField 2 f s (position z)) +
          pairKernelVelocityDerivSecond Q z z' (rieszField 2 f s (position z'))) := by
        rw [hBchain, hFQ]
        ring
    _ = physIncCompKernel D N s t t' (softCutoffScale σ N) z z' -
        (inner ℝ (beG Q z z') (rieszField 2 f s (position z)) +
          inner ℝ (beG Q z' z) (rieszField 2 f s (position z'))) := by
        rw [← hcomp, hinner1, hinner2', hinner2]

/-- The free-transport increment of the physical backward error equals the
pair average of the canonical composition kernel `S_d` at the soft cutoff,
minus `N` times the repeated-pair sum of the velocity gradient against the
full Riesz field. -/
theorem exactCoulombFreeTransportTermIncrement_eq
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 2 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {T s t t' : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (ht : t ∈ Set.Icc s T)
    (ht' : t' ∈ Set.Icc t T) (Z : Config N) :
    exactCoulombFreeTransportTermIncrement D T N s t t' Z =
      pairKernelAverage
          (physIncCompKernel D N s t t' (softCutoffScale σ N)) Z -
        (N : ℝ) * forceRepeatedPairSum
          (beG (physIncrementKernel D N s t t'))
          (fun x _ : Phase => rieszField 2 f s (position x)) N Z := by
  classical
  let Q : Phase → Phase → ℝ := physIncrementKernel D N s t t'
  let g : Phase → Phase → Pos := beG Q
  let S : Phase → Phase → ℝ :=
    physIncCompKernel D N s t t' (softCutoffScale σ N)
  let E : Phase → Pos := fun x => rieszField 2 f s (position x)
  let h : Phase → Phase → ℝ := fun x y => inner ℝ (g x y) (E x)
  have hsummand : ∀ i j : Fin N, i < j →
      (derivWithin (fun r : ℝ =>
          exactCoulombPhysicalKernel D N t' r (Z i) (Z j) -
            exactCoulombPhysicalKernel D N t r (Z i) (Z j))
          (softTimeInterval T) s +
        pairKernelPositionDerivFirst Q (Z i) (Z j) (configVelocity Z i) +
        pairKernelPositionDerivSecond Q (Z i) (Z j) (configVelocity Z j))
      = S (Z i) (Z j) - (h (Z i) (Z j) + h (Z j) (Z i)) := by
    intro i j _
    have hpt := freeTransport_summand_eq D (by omega : 1 ≤ N) hTpos hT hs ht ht' (Z i) (Z j)
    simpa only [Q, S, h, g, E, configVelocity] using hpt
  have hstep : exactCoulombFreeTransportTermIncrement D T N s t t' Z =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        if i < j then (S (Z i) (Z j) - (h (Z i) (Z j) + h (Z j) (Z i))) else 0 := by
    unfold exactCoulombFreeTransportTermIncrement
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i < j
    · rw [ite_eq_left hij, ite_eq_left hij]
      simpa only [Q, S, h, g, E] using hsummand i j hij
    · rw [ite_eq_right hij, ite_eq_right hij]
  let A : ℝ := ∑ i : Fin N, ∑ j : Fin N,
    if i < j then S (Z i) (Z j) else 0
  let B : ℝ := ∑ i : Fin N, ∑ j : Fin N,
    if i < j then (h (Z i) (Z j) + h (Z j) (Z i)) else 0
  let C : ℝ := ∑ i : Fin N, ∑ j : Fin N,
    if i ≠ j then h (Z i) (Z j) else 0
  have hAB : (∑ i : Fin N, ∑ j : Fin N,
      if i < j then (S (Z i) (Z j) - (h (Z i) (Z j) + h (Z j) (Z i))) else 0) =
      A - B := by
    dsimp [A, B]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i < j <;> simp [hij]
  have hBC : B = C := by
    dsimp [B, C]
    exact (sum_ne_eq_sum_lt_add_swap (N := N) (fun i j => h (Z i) (Z j))).symm
  have hpaira : pairKernelAverage S Z = (N : ℝ)⁻¹ * A := rfl
  have hforce : forceRepeatedPairSum g (fun x _ : Phase => E x) N Z =
      (N : ℝ)⁻¹ ^ 2 * C := by
    dsimp [C, h, g, E]
    rfl
  calc exactCoulombFreeTransportTermIncrement D T N s t t' Z
      = (N : ℝ)⁻¹ * (A - B) := by
        rw [hstep, hAB]
    _ = (N : ℝ)⁻¹ * A - (N : ℝ)⁻¹ * B := by ring
    _ = pairKernelAverage S Z -
          (N : ℝ) * forceRepeatedPairSum g (fun x _ : Phase => E x) N Z := by
        rw [hpaira, hBC, hforce]
        field_simp

end RieszChaos.ProofsB.E4Inc
