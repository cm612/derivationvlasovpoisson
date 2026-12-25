module

public import RieszChaos.ProofsB.ECGlobalStopped
public import RieszChaos.ProofsB.ECReductions

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

/-- **Closing term for `RieszChaos.exactCoulomb_identity`.** Given the
static analytic inputs (uniform telescoping on `(0,T]`, horizon compatibility,
terminal-supremum `L¹` bounds at horizon `T`, both quadratic-supremum bounds,
global pathwise integrability, and joint measurability), the frozen
exact-Coulomb identity holds with the explicit rate `ecGammaStar σ`. -/
theorem exactCoulomb_identity_of_inputs
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hTel : ∀ᶠ N : ℕ in atTop, ∀ t ∈ Set.Ioc (0 : ℝ) T,
      ExactCoulombBackwardTelescopes D t N)
    (hTruncT : ExactCoulombTruncatedSupL1Bound D T)
    (hDiscT : ExactCoulombDiscardedSupL1Bound D T)
    (hQuadTruncSup : ExactCoulombTruncatedQuadraticSupBound D T)
    (hQuadDiscSup : ExactCoulombDiscardedQuadraticSupBound D T)
    (hInts : ∀ᶠ N : ℕ in atTop, EcGlobalPathIntegrable D T N)
    (hJointMeas : ∀ᶠ N : ℕ in atTop, Measurable (fun p : Config N × ℝ =>
      (if exactCoulombLambda (D.S N) f p.2 p.1 ≤
          ecGammaStar σ * Real.log (N : ℝ)
        then ecGlobalEnvelope D T N p.2 (D.S N p.2 p.1) else 0)))
    (hTermMeas : ∀ᶠ N : ℕ in atTop, EcGlobalTermMeasurable D T N) :
    ∃ γ : ℝ, 0 < γ ∧ ExactCoulombStoppedRemainderSmall D T γ :=
  ⟨ecGammaStar σ, ecGammaStar_pos D.base.hσ0 D.base.hσ,
    exactCoulomb_stoppedRemainderSmall_of_inputs D hTpos hT
      (ecGammaStar_pos D.base.hσ0 D.base.hσ) (ecGammaStar_lt D.base.hσ0 D.base.hσ)
      hTel hTruncT hDiscT hQuadTruncSup hQuadDiscSup hInts hJointMeas
      hTermMeas D.base.hσ0 D.base.hσ⟩

/-- **Closing term from the reduced analytic predicates.** The telescoping
input is replaced by the three explicit path predicates of `ECTelescoping`,
the truncated terminal-supremum `L¹` bound by the frozen `L²` bound
`exactCoulomb_softerror_bound_truncated`, and the discarded bound by M3's
non-pairing residual predicate. -/
theorem exactCoulomb_identity_of_L2_and_nonPairing
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hFTC : ∀ᶠ N : ℕ in atTop, ∀ t ∈ Set.Ioc (0 : ℝ) T,
      ExactCoulombPkernelPathFTC D t N)
    (hSplit : ∀ᶠ N : ℕ in atTop, ∀ t ∈ Set.Ioc (0 : ℝ) T,
      ExactCoulombPairingSplit D t N)
    (hQint : ∀ᶠ N : ℕ in atTop, ∀ t ∈ Set.Ioc (0 : ℝ) T,
      ExactCoulombQuadraticPathIntegrable D t N)
    (hL2 : ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T,
        exactCoulombBackwardErrorTruncatedL2 D T N s ≤
          ENNReal.ofReal (C * exactCoulombErrorFactorLog σ N k))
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
  have hTel : ∀ᶠ N : ℕ in atTop, ∀ t ∈ Set.Ioc (0 : ℝ) T,
      ExactCoulombBackwardTelescopes D t N := by
    filter_upwards [hFTC, hSplit, hQint, eventually_ge_atTop 1]
      with N h1 h2 h3 hN
    intro t ht
    exact exactCoulomb_backwardTelescopes_of_pathFTC_and_split D N hN ht.1 (ht.2.trans hT)
      (h1 t ht) (h2 t ht) (h3 t ht)
  have hTruncT : ExactCoulombTruncatedSupL1Bound D T := by
    refine exactCoulomb_truncatedSupL1Bound_of_L2 D hTpos hT hL2 ?_
    filter_upwards [hTermMeas] with N hTM
    intro s hs
    exact ((hTM s hs).1).aemeasurable
  have hDiscT : ExactCoulombDiscardedSupL1Bound D T :=
    exactCoulomb_discardedSupL1Bound_of_nonPairing D hTpos hT hRes
  exact exactCoulomb_identity_of_inputs D hTpos hT hTel hTruncT hDiscT
    hQuadTruncSup hQuadDiscSup hInts hJointMeas hTermMeas

/-- **Closing term with the explicit reduced inputs.**  The telescoping input
is the three path predicates of `ECTelescoping`; the truncated `L²` bound is
obtained from the four explicit inputs of `M2TruncatedL2Reduction`; the
discarded bound is obtained from `ExactCoulombDiscNonPairingBound`; the
quadratic terminal-supremum bounds, global pathwise integrability and three
measurability properties remain as explicit hypotheses. -/
theorem exactCoulomb_identity_of_explicit_inputs
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hFTC : ∀ᶠ N : ℕ in atTop, ∀ t ∈ Set.Ioc (0 : ℝ) T,
      ExactCoulombPkernelPathFTC D t N)
    (hSplit : ∀ᶠ N : ℕ in atTop, ∀ t ∈ Set.Ioc (0 : ℝ) T,
      ExactCoulombPairingSplit D t N)
    (hQint : ∀ᶠ N : ℕ in atTop, ∀ t ∈ Set.Ioc (0 : ℝ) T,
      ExactCoulombQuadraticPathIntegrable D t N)
    (hZero : ExactCoulombTruncatedSelfZero D T)
    (hCont : ExactCoulombTruncatedContinuity D T)
    (hTMeas : ExactCoulombTruncatedMeasurable D T)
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
  have hL2 := exactCoulomb_softerror_bound_truncated_of_inputs D hTpos hT
    hZero hCont hTMeas hInc
  exact exactCoulomb_identity_of_L2_and_nonPairing D hTpos hT hFTC hSplit hQint hL2 hRes
    hQuadTruncSup hQuadDiscSup hInts hJointMeas hTermMeas

end RieszChaos.ProofsB
