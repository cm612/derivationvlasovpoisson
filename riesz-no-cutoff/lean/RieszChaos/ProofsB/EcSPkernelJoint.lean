module

public import RieszChaos.ProofsB.EcSPkernelGrad

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB.EcS

open RieszChaos RieszChaos.ProofsB

/-- **Task 1 (transferred to the exact operators).**  The phase gradient of the
exact-Coulomb kernel `D.ops.Pkernel N s t` is jointly continuous in `((s,t), x)` on
`(softTimeInterval T0)² × (Phase × Phase)`, for `N ≥ 1` and a probability law `f 0`. -/
theorem ecs_Pkernel_fderiv_joint {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)] :
    ContinuousOn (fun q : (ℝ × ℝ) × (Phase × Phase) =>
      fderiv ℝ (fun y : Phase × Phase => D.ops.Pkernel N q.1.1 q.1.2 y.1 y.2) q.2)
      ((softTimeInterval T0 ×ˢ softTimeInterval T0) ×ˢ (Set.univ : Set (Phase × Phase))) := by
  have hG := EcS.ecs_kp10_fderiv_joint (ecWK D hN) (ecTX_cont D hN) (ecTXM_bound D hN)
  refine ContinuousOn.congr hG.continuousOn ?_
  rintro ⟨⟨s, t⟩, x⟩ ⟨⟨hs, ht⟩, _⟩
  have hfun : (fun y : Phase × Phase => D.ops.Pkernel N s t y.1 y.2) =
      (fun y : Phase × Phase => M6.kp10P (ecWK D hN) (ecTX D N) s t y.1 y.2) := by
    funext y
    exact (exactCoulomb_Pkernel_eq_canon D hN hs ht y.1 y.2).trans
      (m6CanonP_eq_kp10P D hN s t y.1 y.2)
  simp only
  rw [hfun]

end RieszChaos.ProofsB.EcS
