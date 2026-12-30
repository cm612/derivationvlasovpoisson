module

public import RieszChaos.ProofsB.ECClosingFinal
public import RieszChaos.ProofsB.ECTruncMeasRestricted

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

/-- **Closing term with the clamped measurability input discharged.** The
restricted auxiliary predicate in `M2TruncatedL2Reduction` is proved by the
soft-terminal measurability theorem. Remaining ten inputs: `hFTC`, `hQint`,
`hCont`, `hInc`, `hRes`, both quadratic suprema, `hInts`, `hJointMeas`, and
`hTermMeas`. -/
theorem exactCoulomb_identity_of_explicit_inputs_clamped
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hFTC : ∀ᶠ N : ℕ in atTop, ∀ t ∈ Set.Ioc (0 : ℝ) T,
      ExactCoulombPkernelPathFTC D t N)
    (hQint : ∀ᶠ N : ℕ in atTop, ∀ t ∈ Set.Ioc (0 : ℝ) T,
      ExactCoulombQuadraticPathIntegrable D t N)
    (hCont : ExactCoulombTruncatedContinuity D T)
    (hInc : ExactCoulombTruncatedIncrementBound D T)
    (hRes : ExactCoulombDiscNonPairingBound D T)
    (hQuadTruncSup : ExactCoulombTruncatedQuadraticSupBound D T)
    (hQuadDiscSup : ExactCoulombDiscardedQuadraticSupBound D T)
    (hInts : ∀ᶠ N : ℕ in atTop, EcGlobalPathIntegrable D T N)
    (hJointMeas : ∀ᶠ N : ℕ in atTop, Measurable (fun p : Config N × ℝ =>
      (if exactCoulombLambda (D.S N) f p.2 p.1 ≤
          ecGammaStar σ * Real.log (N : ℝ)
        then ecGlobalEnvelope D T N p.2 (D.S N p.2 p.1) else 0)))
    (hTermMeas : ∀ᶠ N : ℕ in atTop, EcGlobalTermMeasurable D T N) :
    ∃ γ : ℝ, 0 < γ ∧ ExactCoulombStoppedRemainderSmall D T γ := by
  have hTMeas : ExactCoulombTruncatedMeasurable D T :=
    exactCoulombTruncatedMeasurable_of_soft D hT
      (exactCoulombTruncatedMeasurable_soft D hTpos hT)
  exact exactCoulomb_identity_of_explicit_inputs' D hTpos hT hFTC hQint hCont
    hTMeas hInc hRes hQuadTruncSup hQuadDiscSup hInts hJointMeas hTermMeas

end RieszChaos.ProofsB
