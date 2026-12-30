module

public import RieszChaos.ProofsB.E4TruncSup.Assembly
public import RieszChaos.ProofsB.M2FourthPair.PhysIncrementPredicate

@[expose] public section

open RieszChaos RieszChaos.ProofsB

/-- Unconditional terminal-supremum bound for the truncated quadratic pair
average, obtained by applying the L4 assembly to the proved physical
fourth-moment increment. -/
theorem exactCoulombTruncatedQuadraticSupBound_proved
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0) :
    ExactCoulombTruncatedQuadraticSupBound D T :=
  E4TruncSup.exactCoulombTruncatedQuadraticSupBound_of_fourthMoment D hTpos hT
    (M2PairFourth.truncatedQuadraticFourthMomentIncrement_predicate_proved D hTpos hT)
