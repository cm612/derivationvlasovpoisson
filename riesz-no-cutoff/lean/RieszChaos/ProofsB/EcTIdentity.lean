module

public import RieszChaos.ProofsB.EcRFinal
public import RieszChaos.ProofsB.EcSTransfer
public import RieszChaos.ProofsB.EcSCont
public import RieszChaos.ProofsB.EcSQuadMeas
public import RieszChaos.ProofsB.ExactCoulombIdentityTrace
public import RieszChaos.ProofsB.EcTFTC

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

set_option maxHeartbeats 800000 in
/-- Conditional stopped-remainder identity. The path-FTC input `hFTC`, the continuity input
`hCont`, the quadratic measurability input `hQuadMeas`, the truncated increment bound `hInc`
and the quadratic sup bounds transfer to the modified flow `EcS.ecsModSetup D` (they depend only
on `Φ` and `ops`, which agree). The remaining inputs for the modified flow are taken as
explicit hypotheses: the non-pairing bound `hRes'` (its transfer from `hRes` for `D` is not
proved here), the quadratic path integrability `hQint'`, the global path integrability
`hInts'`, the joint measurability `hJointMeas'`, and the discarded inner-sup measurability
`hDiscMeas'`. -/
theorem ect_identity_conditional (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hTpos : 0 < T)
    (hT : T ≤ T0)
    (hInc : ExactCoulombTruncatedIncrementBound D T)
    (hRes' : ExactCoulombDiscNonPairingBound (EcS.ecsModSetup D) T)
    (hQuadTruncSup : ExactCoulombTruncatedQuadraticSupBound D T)
    (hQuadDiscSup : ExactCoulombDiscardedQuadraticSupBound D T)
    (hQint' : ∀ᶠ N : ℕ in atTop, ∀ t ∈ Set.Ioc (0 : ℝ) T,
      ExactCoulombQuadraticPathIntegrable (EcS.ecsModSetup D) t N)
    (hInts' : ∀ᶠ N : ℕ in atTop, EcGlobalPathIntegrable (EcS.ecsModSetup D) T N)
    (hJointMeas' : ∀ᶠ N : ℕ in atTop, Measurable (fun p : Config N × ℝ =>
      (if exactCoulombLambda ((EcS.ecsModSetup D).S N) f p.2 p.1 ≤
          ecGammaStar σ * Real.log (N : ℝ)
        then ecGlobalEnvelope (EcS.ecsModSetup D) T N p.2 ((EcS.ecsModSetup D).S N p.2 p.1) else 0)))
    (hDiscMeas' : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      Measurable (fun y : Config N => exactCoulombBackwardErrorDiscInnerSup (EcS.ecsModSetup D) T N s y)) :
    ∃ γ : ℝ, 0 < γ ∧ ExactCoulombStoppedRemainderSmall D T γ := by
  have : IsProbabilityMeasure (vlasovMeasure f 0) := ec_isProbabilityMeasure_vlasovMeasure_zero D
  have hFTC : ∀ᶠ N : ℕ in atTop, ∀ t ∈ Set.Ioc (0 : ℝ) T,
      ExactCoulombPkernelPathFTC (EcS.ecsModSetup D) t N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact ect_pkernel_FTC (EcS.ecsModSetup D) D.base.hT0 hN hTpos hT
  have hCont : ExactCoulombTruncatedContinuity (EcS.ecsModSetup D) T :=
    EcS.ecs_hCont (EcS.ecsModSetup D) hTpos hT
  have hQuadMeas : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      Measurable (fun y : Config N => ecQuadTruncSup (EcS.ecsModSetup D) T N s y) :=
    EcS.ecs_hQuadMeas (EcS.ecsModSetup D) hTpos hT
  obtain ⟨γ, hγ, hS⟩ := ecr_identity_final (EcS.ecsModSetup D) hTpos hT hFTC hQint' hCont hInc hRes'
    hQuadTruncSup hQuadDiscSup hInts' hJointMeas' hDiscMeas' hQuadMeas
  exact ⟨γ, hγ, EcS.ecs_stoppedRemainder_transfer D D.base.limiting D.base.hT0 hS⟩

end RieszChaos.ProofsB
