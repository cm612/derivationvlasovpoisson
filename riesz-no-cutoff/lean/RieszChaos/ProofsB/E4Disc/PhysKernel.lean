module

public import RieszChaos.ProofsB.E4Disc.AlgebraFinal
public import RieszChaos.ProofsB.E4Inc.E4IncPhysBoundsCore
public import RieszChaos.ProofsB.E4Inc.E4IncPhysBounds
public import RieszChaos.ProofsB.E4Inc.E4IncIncrementDecompBase
public import RieszChaos.ProofsB.EcSPkernelJoint
public import RieszChaos.ProofsB.ExactCoulombIdentityDiagonal
public import RieszChaos.ProofsB.EcSPhysGrad
public import RieszChaos.ProofsB.E4Free.E4FreeQuadFinal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology Finset
open scoped Topology ENNReal NNReal InnerProductSpace

namespace RieszChaos.ProofsB.E4Disc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E4Inc
open RieszChaos.ProofsB.E3

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

/-- Uniform `d⁻³` bound on the velocity gradient of the physical backward
kernel. -/
theorem physKernel_beG_norm_le (D : ExactCoulombSetup σ T0 χ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ s ∈ softTimeInterval T0, ∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
        ‖beG (fun z z' => exactCoulombPhysicalKernel D N t s z z') z z'‖ ≤
          C / (softCutoffScale σ N) ^ 3 := by
  obtain ⟨M, hM0, hM⟩ := soft_backward_flow_fderiv_bound D.base.limiting D.frame D.base.hT0
  obtain ⟨Cp, hCp0, hCp⟩ := D.ops.Pkernel_phase_deriv_bounded
  refine ⟨2 * M * Cp, by positivity, ?_⟩
  intro N hN s hs t ht z z'
  have hMslice : ∀ w : Phase, ‖fderiv ℝ (fun z : Phase => D.Φ 0 s z) w‖ ≤ M := hM s hs
  have hfun : physIncrementKernel D N s s t =
      fun z z' => exactCoulombPhysicalKernel D N t s z z' := by
    funext z z'
    unfold physIncrementKernel E3.qKernelD exactCoulombPhysicalKernel
    rw [ec_Pkernel_diagonal_zero D hN hs (D.Φ 0 s z) (D.Φ 0 s z')]
    ring
  have hbe := beG_physIncrementKernel_norm_le_grad D hN hs hs ht hMslice z z'
  have hgraph := qKernelD_gradNormKernel_le_record D hN hs hs ht hCp
    (D.Φ 0 s z) (D.Φ 0 s z')
  have hd3 : 0 < (softCutoffScale σ N) ^ 3 := by
    have := softCutoffScale_pos (σ := σ) (by omega : 0 < N); positivity
  calc ‖beG (fun z z' => exactCoulombPhysicalKernel D N t s z z') z z'‖
      = ‖beG (physIncrementKernel D N s s t) z z'‖ := by rw [hfun]
    _ ≤ M * gradNormKernel (qKernelD D N s s t) (D.Φ 0 s z) (D.Φ 0 s z') := hbe
    _ ≤ M * (2 * Cp / (softCutoffScale σ N) ^ 3) :=
        mul_le_mul_of_nonneg_left hgraph hM0
    _ = 2 * M * Cp / (softCutoffScale σ N) ^ 3 := by ring

lemma physKernel_beG_measurable (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} {t s : ℝ}
    (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0) :
    Measurable (fun p : Phase × Phase =>
      beG (fun z z' => exactCoulombPhysicalKernel D N t s z z') p.1 p.2) :=
  be_beG_measurable (contDiff_physKernel_phase D hs ht)

lemma beG_eq_comp_inr {Q : Phase → Phase → ℝ}
    (hQ : Differentiable ℝ (fun p : Phase × Phase => Q p.1 p.2)) (z z' : Phase) :
    beG Q z z' = (InnerProductSpace.toDual ℝ Pos).symm
        ((fderiv ℝ (fun p : Phase × Phase => Q p.1 p.2) (z, z')).comp
          ((ContinuousLinearMap.inr ℝ Pos Pos).prod 0)) := by
  unfold beG gradient
  rw [← be_fderiv_slice2 (P := fun q : Phase × Phase => Q q.1 q.2) hQ z.1 z.2 z']

/-- Continuity in the terminal time of the velocity gradient of the physical
backward kernel at a fixed phase pair. -/
theorem physKernel_beG_cont_t (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {s : ℝ} (hs : s ∈ softTimeInterval T0) (z z' : Phase) :
    ContinuousOn (fun t : ℝ =>
      beG (fun z z' => exactCoulombPhysicalKernel D N t s z z') z z')
      (softTimeInterval T0) := by
  let φ : Phase → Phase := fun w => D.Φ 0 s w
  have hφcd : ContDiff ℝ 1 φ := EcS.ecs_slice_contDiff D hs
  let Ψ : Phase × Phase → Phase × Phase := fun p => (φ p.1, φ p.2)
  have hΨcd : ContDiff ℝ 1 Ψ := (hφcd.comp contDiff_fst).prodMk (hφcd.comp contDiff_snd)
  have hΨd : Differentiable ℝ Ψ := hΨcd.differentiable one_ne_zero
  let M : Pos →L[ℝ] (Phase × Phase) :=
    (fderiv ℝ Ψ (z, z')).comp ((ContinuousLinearMap.inr ℝ Pos Pos).prod 0)
  -- joint continuity of the derivative of `Pkernel`
  have hfd_cont : ContinuousOn (fun t : ℝ =>
      fderiv ℝ (fun y : Phase × Phase => D.ops.Pkernel N s t y.1 y.2)
        (Ψ (z, z'))) (softTimeInterval T0) := by
    have hj := EcS.ecs_Pkernel_fderiv_joint D hN
    have hmap : ContinuousOn (fun t : ℝ =>
        (((s, t), Ψ (z, z')) : (ℝ × ℝ) × (Phase × Phase))) (softTimeInterval T0) := by
      refine ContinuousOn.prodMk (continuousOn_const.prodMk continuousOn_id) continuousOn_const
    have hcomp := hj.comp hmap (fun t ht => ⟨⟨hs, ht⟩, mem_univ _⟩)
    simpa [Function.comp_def] using hcomp
  have hcomp_cont : ContinuousOn (fun t : ℝ =>
      (fderiv ℝ (fun y : Phase × Phase => D.ops.Pkernel N s t y.1 y.2)
        (Ψ (z, z'))).comp M) (softTimeInterval T0) :=
    hfd_cont.clm_comp continuousOn_const
  have hbe_cont : ContinuousOn (fun t : ℝ =>
      (InnerProductSpace.toDual ℝ Pos).symm
        ((fderiv ℝ (fun y : Phase × Phase => D.ops.Pkernel N s t y.1 y.2)
          (Ψ (z, z'))).comp M)) (softTimeInterval T0) :=
    ((InnerProductSpace.toDual ℝ Pos).symm.continuous.comp_continuousOn hcomp_cont)
  refine hbe_cont.congr ?_
  intro t ht
  beta_reduce
  -- identify with `beG` of the physical kernel
  have hQcd : ContDiff ℝ 1 (fun p : Phase × Phase =>
      exactCoulombPhysicalKernel D N t s p.1 p.2) :=
    contDiff_physKernel_phase (N := N) D hs ht
  have hQd : Differentiable ℝ (fun p : Phase × Phase =>
      exactCoulombPhysicalKernel D N t s p.1 p.2) := hQcd.differentiable one_ne_zero
  have hKd : DifferentiableAt ℝ (fun y : Phase × Phase =>
      D.ops.Pkernel N s t y.1 y.2) (Ψ (z, z')) :=
    ((D.ops.Pkernel_phase_contDiff N s hs t ht).differentiable one_ne_zero) _
  have hchain : fderiv ℝ (fun p : Phase × Phase =>
      exactCoulombPhysicalKernel D N t s p.1 p.2) (z, z') =
      (fderiv ℝ (fun y : Phase × Phase => D.ops.Pkernel N s t y.1 y.2) (Ψ (z, z'))).comp
        (fderiv ℝ Ψ (z, z')) := by
    have hfun2 : (fun p : Phase × Phase => exactCoulombPhysicalKernel D N t s p.1 p.2) =
        (fun y : Phase × Phase => D.ops.Pkernel N s t y.1 y.2) ∘ Ψ := rfl
    rw [hfun2]
    exact fderiv_comp (z, z') hKd (hΨd (z, z'))
  have h1 := beG_eq_comp_inr (Q := fun z z' => exactCoulombPhysicalKernel D N t s z z')
    hQd z z'
  rw [h1, hchain]
  simp only [M, ContinuousLinearMap.comp_assoc]

end RieszChaos.ProofsB.E4Disc
