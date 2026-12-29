module

public import RieszChaos.ProofsB.VarSup.ECReduction
public import RieszChaos.ProofsB.VarSup.ECPath
public import RieszChaos.ProofsB.VarSup.ECEnvelope

/-! # The stopped exact-Coulomb identity from the four quantitative bounds
(TeX 3354–3396). -/

@[expose] public section

namespace RieszChaos.ProofsB

/-- Assemble the identity using the modified flow only on the null
collision set. The four estimates depend on the original setup. -/
theorem varSup_ec_identity {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hInc : ExactCoulombTruncatedIncrementBound D T)
    (hRes : ExactCoulombDiscNonPairingBound D T)
    (hQuadTruncSup : ExactCoulombTruncatedQuadraticSupBound D T)
    (hQuadDiscSup : ExactCoulombDiscardedQuadraticSupBound D T) :
    ∃ γ : ℝ, 0 < γ ∧ ExactCoulombStoppedRemainderSmall D T γ := by
  let _ := ec_isProbabilityMeasure_vlasovMeasure_zero D
  exact varSup_ec_reduction D hTpos hT hInc hRes hQuadTruncSup hQuadDiscSup
    (varSup_ec_path D hTpos hT) (varSup_ec_joint D hTpos hT (ecGammaStar σ))

end RieszChaos.ProofsB
