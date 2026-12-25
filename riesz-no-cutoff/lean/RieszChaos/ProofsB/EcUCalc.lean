module

public import RieszChaos.ProofsB.EcTAB
public import RieszChaos.ProofsB.EcSPhysGrad

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
/-- The phase-time derivative of the backward characteristics. -/
lemma ecu_uniqueDiff_slab (T0 : ℝ) (hT0 : 0 < T0) (s : ℝ) (hs : s ∈ softTimeInterval T0)
    (p : Phase × Phase) :
    UniqueDiffWithinAt ℝ (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))) (s, p) := by
  refine UniqueDiffWithinAt.prod ?_ ?_
  · exact uniqueDiffOn_Icc hT0 s hs
  · exact uniqueDiffWithinAt_univ

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
/-- The time-derivative of the backward characteristics, computed in the joint
`(time, phase pair)` variables, equals the derivative of the one-variable curve
`r ↦ (Φ 0 r z, Φ 0 r z')`. -/
lemma ecu_fderivWithin_F3_time (D : ExactCoulombSetup σ T0 χ f) (hT0 : 0 < T0)
    {s : ℝ} (hs : s ∈ softTimeInterval T0) (p : Phase × Phase) :
    fderivWithin ℝ (ect_F3 D) (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase)))
        (s, p) (1, 0) =
      fderivWithin ℝ (fun r : ℝ => (D.Φ 0 r p.1, D.Φ 0 r p.2)) (softTimeInterval T0) s 1 := by
  have hdiff : DifferentiableWithinAt ℝ (ect_F3 D)
      (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))) (s, p) :=
    ((ect_F3_contDiffOn D).differentiableOn (by norm_num)) (s, p) ⟨hs, mem_univ _⟩
  have hF := hdiff.hasFDerivWithinAt
  have hι : HasDerivWithinAt (fun r : ℝ => (r, p)) ((1 : ℝ), (0 : Phase × Phase))
      (softTimeInterval T0) s :=
    (hasDerivAt_id s).hasDerivWithinAt.prodMk (hasDerivWithinAt_const s _ _)
  have hmaps : MapsTo (fun r : ℝ => (r, p)) (softTimeInterval T0)
      (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))) :=
    fun r hr => ⟨hr, mem_univ _⟩
  have hcomp := hF.comp_hasDerivWithinAt s hι hmaps
  have hd := hcomp.derivWithin (uniqueDiffOn_Icc hT0 s hs)
  exact hd.symm

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
/-- Chain rule for the physical pair kernel in the phase variables. -/
lemma ecu_fderiv_phys_chain (D : ExactCoulombSetup σ T0 χ f) (hT0 : 0 < T0)
    {N : ℕ} [IsProbabilityMeasure (vlasovMeasure f 0)] {s t : ℝ}
    (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0) (z z' w w' : Phase) :
    fderiv ℝ (fun p : Phase × Phase => exactCoulombPhysicalKernel D N t s p.1 p.2)
        (z, z') (w, w') =
      fderiv ℝ (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2)
        (ect_F3 D (s, (z, z')))
        (fderivWithin ℝ (ect_F3 D) (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase)))
          (s, (z, z')) (0, (w, w'))) := by
  have hdiffF : DifferentiableWithinAt ℝ (ect_F3 D)
      (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))) (s, (z, z')) :=
    ((ect_F3_contDiffOn D).differentiableOn (by norm_num)) (s, (z, z')) ⟨hs, mem_univ _⟩
  have hFs := hdiffF.hasFDerivWithinAt
  have hslice : HasFDerivAt (fun p : Phase × Phase => (s, p))
      ((0 : (Phase × Phase) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Phase × Phase)))
      (z, z') :=
    (hasFDerivAt_const s (z, z')).prodMk (hasFDerivAt_id (z, z'))
  have hmaps : MapsTo (fun p : Phase × Phase => (s, p)) univ
      (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))) :=
    fun p _ => Set.mk_mem_prod hs (mem_univ p)
  have hGa0 := hslice.hasFDerivWithinAt (s := univ)
  have hG0 := hFs.comp (z, z') hGa0 hmaps
  have hGa := hasFDerivWithinAt_univ.mp hG0
  have hP : ContDiff ℝ 1 (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2) :=
    D.ops.Pkernel_phase_contDiff N s hs t ht
  have hPd := (hP.differentiable (by norm_num) (ect_F3 D (s, (z, z')))).hasFDerivAt
  have hcomp := HasFDerivAt.comp (z, z') hPd hGa
  have hfun : (fun p : Phase × Phase => exactCoulombPhysicalKernel D N t s p.1 p.2) =
      ((fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2) ∘
        (ect_F3 D ∘ fun p : Phase × Phase => (s, p))) := rfl
  rw [hfun, hcomp.fderiv]
  simp [ContinuousLinearMap.comp_apply]

end RieszChaos.ProofsB
