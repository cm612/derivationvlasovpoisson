module

public import RieszChaos.ProofsB.EcRTruncMeas
public import RieszChaos.ProofsB.EcQTerm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology Set

namespace RieszChaos.ProofsB

open RieszChaos

/-- **Final assembly (task 5).**  Relative to `exactCoulomb_identity_of_explicit_inputs'`,
the inputs `hSplit` (pairing split), `hZero` (truncated self-zero) and `hTMeas`
(now the window version `ecr_TruncatedMeasurable`) are discharged.  The truncated
terminal-supremum component of `EcGlobalTermMeasurable` is discharged from
`ExactCoulombTruncatedContinuity`; the remaining components are explicit inputs
`hDiscMeas` and `hQuadMeas`. -/
theorem ecr_identity_final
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
    (hDiscMeas : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      Measurable (fun y : Config N => exactCoulombBackwardErrorDiscInnerSup D T N s y))
    (hQuadMeas : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      Measurable (fun y : Config N => ecQuadTruncSup D T N s y)) :
    ∃ γ : ℝ, 0 < γ ∧ ExactCoulombStoppedRemainderSmall D T γ := by
  have hTermMeas : ∀ᶠ N : ℕ in atTop, EcGlobalTermMeasurable D T N := by
    filter_upwards [ecq_truncInnerSup_measurable D hTpos hT hCont, hDiscMeas, hQuadMeas]
      with N h1 h2 h3
    intro s hs
    exact ⟨h1 s hs, h2 s hs, h3 s hs⟩
  exact ecr_identity_of_inputs D hTpos hT hFTC hQint hCont hInc hRes hQuadTruncSup
    hQuadDiscSup hInts hJointMeas hTermMeas

end RieszChaos.ProofsB
