module

public import RieszChaos.ProofsB.Cut.OuterMixScoreKernel
public import RieszChaos.ProofsB.Cut.SubMixturePhysicalReg

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory

set_option maxHeartbeats 640000 in
theorem cut_outer_mix_soft_lag (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N)) {N : ℕ} (hN : 1 ≤ N)
    {a r h : ℝ} (hA : 0 < a) (hAR : a ≤ r) (hh : 0 < h) :
    let q := bKernel (cut_outer_soft_pair D N a r)
    let p := micTriKernel D.T h q D.flow.Φ
    TransportDifferentiable D.T (D.S N) (fun t W => pairKernelAverage (p t) W) ∧
    ∀ {s : ℝ}, s ∈ profileTimeInterval D.T → ∀ {X : Config N}, IsCollisionFree X →
      particleTransportDerivative D.T (D.S N) (fun t W => pairKernelAverage (p t) W) s X =
        pairKernelAverage (micTriDrift D.T h q D.flow.Φ s) X +
        (N:ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, if i < j then micForcePair D.α D.g p s X i j else 0 := by
  intro q p
  obtain ⟨hQc,hQd,hQg⟩ := cut_outer_mix_soft_kernel_regular D hm ha hN hA hAR
  have hpD (t : ℝ) (ht : t ∈ profileTimeInterval D.T) (w : Phase × Phase) :
      DifferentiableAt ℝ (fun y : Phase × Phase => p t y.1 y.2) w :=
    msh_micTri_differentiableAt D.hT D.frame hh hQc hQd hQg ht w
  have hpG : ContinuousOn (fun w : ℝ × Phase × Phase =>
      fderiv ℝ (fun y : Phase × Phase => p w.1 y.1 y.2) w.2)
      (profileTimeInterval D.T ×ˢ univ) :=
    msh_micTri_fderiv_continuousOn D.hT D.frame hh hQc hQd hQg
  exact mic_lagWeak_transport D.hT D.frame (D.hS N) p (micTriDrift D.T h q D.flow.Φ)
    hpD hpG (fun t ht z w => mic_tri_hasDerivWithinAt D.hT D.frame hh hQc ht z w)

set_option maxHeartbeats 660000 in
theorem cut_outer_mix_soft_primitive_smooth (D : CutTrial) {N : ℕ} {a r h : ℝ}
    (hΦ : cut_flow_smooth D)
    (hQ : CutParam (fun t (w : Phase × Phase) => bKernel (cut_outer_soft_pair D N a r)
      (micClamp D.T t) w.1 w.2)) :
    ContDiff ℝ 1 (fun w : ℝ × Phase × Phase =>
      micTriKernel D.T h (bKernel (cut_outer_soft_pair D N a r)) D.flow.Φ w.1 w.2.1 w.2.2) := by
  let q := bKernel (cut_outer_soft_pair D N a r)
  let Q (t : ℝ) (w : Phase × Phase) := q (micClamp D.T t) w.1 w.2
  have he (w : ℝ × Phase × Phase) : (∫ u in (0:ℝ)..h, (1-u/h) •
      Q (micClamp D.T (w.1+u))
        (D.flow.Φ (micClamp D.T (w.1+u)) w.1 w.2.1,
          D.flow.Φ (micClamp D.T (w.1+u)) w.1 w.2.2)) =
      micTriKernel D.T h q D.flow.Φ w.1 w.2.1 w.2.2 := by
    unfold Q micTriKernel
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only
    rw [micClamp_of_mem (micClamp_mem D.hT _),smul_eq_mul]
  have H := cut_sub_triangular_smooth D hΦ Q hQ h
  simpa only [he] using H

end RieszChaos.ProofsB
