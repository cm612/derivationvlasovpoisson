module

public import RieszChaos.ProofsB.ECClosing
public import RieszChaos.ProofsB.ECSelfZero
public import RieszChaos.ProofsB.ECPairing2

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

/-- **Improved closing term for `RieszChaos.exactCoulomb_identity`.**
Relative to `exactCoulomb_identity_of_explicit_inputs`, two of the thirteen
inputs are discharged unconditionally here:

* `ExactCoulombPairingSplit D t N` for all `t ∈ (0,T]` and eventually all `N`
  is `exactCoulombPairingSplit_proof` (`ECPairing2.lean`), using the
  regularised pairing integral identity `ec_pairing_integral_eq_m` and Fubini
  for the difference pairing;
* `ExactCoulombTruncatedSelfZero D T` is
  `exactCoulombTruncatedSelfZero_proof` (`ECSelfZero.lean`), using the
  identification of the record's `Pkernel` with the canonical weak-chain
  kernel `m6CanonP` and the explicit diagonal derivative formula.

The remaining eleven inputs are listed in `REPORT.md`. -/
theorem exactCoulomb_identity_of_explicit_inputs'
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hFTC : ∀ᶠ N : ℕ in atTop, ∀ t ∈ Set.Ioc (0 : ℝ) T,
      ExactCoulombPkernelPathFTC D t N)
    (hQint : ∀ᶠ N : ℕ in atTop, ∀ t ∈ Set.Ioc (0 : ℝ) T,
      ExactCoulombQuadraticPathIntegrable D t N)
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
  have hSplit : ∀ᶠ N : ℕ in atTop, ∀ t ∈ Set.Ioc (0 : ℝ) T,
      ExactCoulombPairingSplit D t N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    intro t ht
    exact exactCoulombPairingSplit_proof D hN ht.1 (ht.2.trans hT)
  have hZero : ExactCoulombTruncatedSelfZero D T :=
    exactCoulombTruncatedSelfZero_proof D hTpos hT
  exact exactCoulomb_identity_of_explicit_inputs D hTpos hT hFTC hSplit hQint
    hZero hCont hTMeas hInc hRes hQuadTruncSup hQuadDiscSup hInts hJointMeas
    hTermMeas

end RieszChaos.ProofsB
