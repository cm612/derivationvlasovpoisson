module

public import RieszChaos.ProofsB.EcSPhysDeriv
public import RieszChaos.ProofsB.EcSPkernelJoint
public import RieszChaos.ProofsB.ECTruncMeas

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB.EcS

open RieszChaos RieszChaos.ProofsB

/-- Spatial slice of the backward characteristic is `C¹`. -/
lemma ecs_slice_contDiff {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {s : ℝ} (hs : s ∈ softTimeInterval T0) :
    ContDiff ℝ 1 (fun z : Phase => D.Φ 0 s z) := by
  have hf : ContDiffOn ℝ 1 (fun z : Phase => (s, z)) (Set.univ : Set Phase) :=
    contDiffOn_const.prodMk contDiffOn_id
  have h := D.frame.contDiffOn_backward.comp hf (fun z _ => ⟨hs, Set.mem_univ z⟩)
  exact (contDiffOn_univ.mp h)

/-- Derivative in the phase pair of the physical kernel `z,z' ↦ Pkernel N s t (Φ 0 s z) (Φ 0 s z')`
at a fixed point and a fixed direction is continuous in the terminal time `t`. -/
lemma ecs_Pk_fderiv_cont_t {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) [IsProbabilityMeasure (vlasovMeasure f 0)] {N : ℕ} (hN : 1 ≤ N) {s : ℝ}
    (hs : s ∈ softTimeInterval T0) (y c : Phase × Phase) :
    ContinuousOn (fun t : ℝ => fderiv ℝ
      (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2) y c)
      (softTimeInterval T0) := by
  have hjoint := ecs_Pkernel_fderiv_joint D hN
  have hmap : ContinuousOn (fun t : ℝ => ((s, t), y) : ℝ → (ℝ × ℝ) × (Phase × Phase))
      (softTimeInterval T0) :=
    ((continuous_const.prodMk continuous_id).prodMk continuous_const).continuousOn
  have hc := hjoint.comp hmap (fun t ht => ⟨⟨hs, ht⟩, Set.mem_univ _⟩)
  exact (ContinuousLinearMap.apply ℝ ℝ c).continuous.comp_continuousOn hc

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Phase gradient of the physical kernel `P_{s,t}(z,z') = Pkernel N s t (Φ 0 s z) (Φ 0 s z')`,
applied to a fixed direction, is continuous in `t`. -/
lemma ecs_physP_fderiv_cont_t {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) [IsProbabilityMeasure (vlasovMeasure f 0)] {N : ℕ} (hN : 1 ≤ N) {s : ℝ}
    (hs : s ∈ softTimeInterval T0) (x c : Phase × Phase) :
    ContinuousOn (fun t : ℝ => fderiv ℝ
      (fun p : Phase × Phase => exactCoulombPhysicalKernel D N t s p.1 p.2) x c)
      (softTimeInterval T0) := by
  set H : Phase × Phase → Phase × Phase := fun p => (D.Φ 0 s p.1, D.Φ 0 s p.2) with hH
  have hslice := ecs_slice_contDiff D hs
  have hHC : ContDiff ℝ 1 H :=
    (hslice.comp contDiff_fst).prodMk (hslice.comp contDiff_snd)
  have hHd : DifferentiableAt ℝ H x := hHC.differentiable one_ne_zero x
  have hfd : ∀ t ∈ softTimeInterval T0,
      fderiv ℝ (fun p : Phase × Phase => exactCoulombPhysicalKernel D N t s p.1 p.2) x c =
        fderiv ℝ (fun y : Phase × Phase => D.ops.Pkernel N s t y.1 y.2) (H x)
          (fderiv ℝ H x c) := by
    intro t ht
    have hG : DifferentiableAt ℝ (fun y : Phase × Phase => D.ops.Pkernel N s t y.1 y.2) (H x) :=
      ((D.ops.Pkernel_phase_contDiff N s hs t ht).differentiable one_ne_zero) (H x)
    have hcomp := fderiv_comp x hG hHd
    have hfun : (fun p : Phase × Phase => exactCoulombPhysicalKernel D N t s p.1 p.2) =
        (fun y : Phase × Phase => D.ops.Pkernel N s t y.1 y.2) ∘ H := rfl
    rw [hfun, hcomp, ContinuousLinearMap.comp_apply]
  have hcont := ecs_Pk_fderiv_cont_t D hN hs (H x) (fderiv ℝ H x c)
  exact hcont.congr (fun t ht => hfd t ht)

/-- The explicit derivative formula, continuous in the terminal time. -/
lemma ecs_physKernel_formula_cont_t {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) [IsProbabilityMeasure (vlasovMeasure f 0)] {N : ℕ} (hN : 1 ≤ N) {s : ℝ}
    (hs : s ∈ softTimeInterval T0) (z z' : Phase) :
    ContinuousOn (fun t : ℝ =>
      ecPkernelDeriv D hN t s (D.Φ 0 s z) (D.Φ 0 s z') +
        fderiv ℝ (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2)
          (D.Φ 0 s z, D.Φ 0 s z')
          (fderivWithin ℝ (fun r : ℝ => (D.Φ 0 r z, D.Φ 0 r z')) (softTimeInterval T0) s 1))
      (softTimeInterval T0) := by
  have hjoint := continuousOn_ecPkernelDeriv D hN
  have hmap : ContinuousOn (fun t : ℝ =>
      (((t, s), (D.Φ 0 s z, D.Φ 0 s z')) : (ℝ × ℝ) × (Phase × Phase)))
      (softTimeInterval T0) :=
    ((continuous_id.prodMk continuous_const).prodMk continuous_const).continuousOn
  have hc1 := hjoint.comp hmap (fun t ht => ⟨⟨ht, hs⟩, Set.mem_univ _⟩)
  have hc2 := ecs_Pk_fderiv_cont_t D hN hs (D.Φ 0 s z, D.Φ 0 s z')
    (fderivWithin ℝ (fun r : ℝ => (D.Φ 0 r z, D.Φ 0 r z')) (softTimeInterval T0) s 1)
  exact hc1.add hc2

/-- The `derivWithin` in `r` of the physical kernel on `[0,T]` equals the explicit formula. -/
lemma ecs_derivWithin_physKernel_eq {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) [IsProbabilityMeasure (vlasovMeasure f 0)] {N : ℕ} (hN : 1 ≤ N) {T s t : ℝ}
    (hTpos : 0 < T) (hT : T ≤ T0) (hsT : s ∈ Set.Icc (0 : ℝ) T)
    (ht : t ∈ softTimeInterval T0) (z z' : Phase) :
    derivWithin (fun r : ℝ => exactCoulombPhysicalKernel D N t r z z') (softTimeInterval T) s =
      ecPkernelDeriv D hN t s (D.Φ 0 s z) (D.Φ 0 s z') +
        fderiv ℝ (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2)
          (D.Φ 0 s z, D.Φ 0 s z')
          (fderivWithin ℝ (fun r : ℝ => (D.Φ 0 r z, D.Φ 0 r z')) (softTimeInterval T0) s 1) := by
  have hs0 : s ∈ softTimeInterval T0 := ⟨hsT.1, hsT.2.trans hT⟩
  have hF := ecs_physKernel_hasDerivWithinAt_formula D hN ht hs0 z z'
  have hsub : softTimeInterval T ⊆ softTimeInterval T0 := Set.Icc_subset_Icc le_rfl hT
  have hF' := hF.mono hsub
  have hU : UniqueDiffWithinAt ℝ (softTimeInterval T) s :=
    (uniqueDiffOn_Icc hTpos) s hsT
  exact hF'.derivWithin hU

end RieszChaos.ProofsB.EcS
