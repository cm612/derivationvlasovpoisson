module

public import RieszChaos.ProofsB.E4Free.E4FreeQuadMain

@[expose] public section

namespace RieszChaos.ProofsB.E4Inc

open RieszChaos

/-- The truncated increment input `hInc`, closed by the proved physical
free-transport/quadratic estimate and the existing physical adapter. -/
theorem exactCoulombTruncatedIncrementBound_proved
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0) :
    ExactCoulombTruncatedIncrementBound D T :=
  exactCoulombTruncatedIncrementBound_of_physFreeQuad D hTpos hT
    (exactCoulombPhysFreeQuadBound_proved D hTpos hT)

end RieszChaos.ProofsB.E4Inc
