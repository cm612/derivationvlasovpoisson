module

public import RieszChaos.ProofsB.E4Free.E4FreeTimeGrad
public import RieszChaos.ProofsB.E4Inc.E4IncPhysBoundsCore
public import RieszChaos.ProofsB.E3Grad.PkernelBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.E4Inc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E3

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

set_option maxHeartbeats 790000 in
/-- Pointwise time-linear bound on the velocity gradient `beG` of the
physical increment kernel `Q = P_{s,t'} - P_{s,t}`. -/
theorem physIncrementKernel_beG_time_le (D : ExactCoulombSetup σ T0 χ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N →
      ∀ s t Tau : ℝ, s ∈ softTimeInterval T0 → t ∈ softTimeInterval T0 →
        Tau ∈ softTimeInterval T0 → s ≤ t → t ≤ Tau →
        ∀ z z' : Phase,
          ‖beG (physIncrementKernel D N s t Tau) z z'‖ ≤
            C * (Tau - t) / (softCutoffScale σ N) ^ 3 := by
  classical
  obtain ⟨Cq, hCq0, hCq⟩ := qKernel_gradNorm_time_le D.base D.frame
  obtain ⟨M, hM0, hMback⟩ := soft_backward_flow_fderiv_bound D.base.limiting D.frame D.base.hT0
  refine ⟨M * Cq, mul_nonneg hM0 hCq0, fun N hN s t Tau hs ht hTau hst htTau z z' => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hM : ∀ w : Phase, ‖fderiv ℝ (fun x : Phase => D.Φ 0 s x) w‖ ≤ M :=
    fun w => hMback s hs w
  have hbe := beG_physIncrementKernel_norm_le_grad D hN1 hs ht hTau hM z z'
  have hkeq : qKernelD D N s t Tau =
      qKernel D.base D.frame N s t Tau :=
    qKernelD_eq_qKernel D hN1 hs ht hTau
  have hgrad : gradNormKernel (qKernelD D N s t Tau)
      (D.Φ 0 s z) (D.Φ 0 s z') ≤
      Cq * (Tau - t) / (softCutoffScale σ N) ^ 3 := by
    rw [hkeq]
    exact hCq N hN s t Tau hs ht hTau hst htTau (D.Φ 0 s z) (D.Φ 0 s z')
  refine hbe.trans ?_
  calc M * gradNormKernel (qKernelD D N s t Tau) (D.Φ 0 s z) (D.Φ 0 s z')
      ≤ M * (Cq * (Tau - t) / (softCutoffScale σ N) ^ 3) :=
        mul_le_mul_of_nonneg_left hgrad hM0
    _ = M * Cq * (Tau - t) / (softCutoffScale σ N) ^ 3 := by ring

end RieszChaos.ProofsB.E4Inc
