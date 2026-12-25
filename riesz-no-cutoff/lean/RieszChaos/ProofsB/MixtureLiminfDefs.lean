module

public import RieszChaos.ProofsB.GaussianLiminfDefs

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators Matrix.Norms.L2Operator

namespace RieszChaos

noncomputable section

/-- The good path event for the mixture reference law at scale `γ = 1/1000`. -/
noncomputable def mixtureLimH {T : ℝ} {f : ℝ → Phase → ℝ} (W : Phase → ℝ)
    (S : (N : ℕ) → ℝ → Config N → Config N) (tSeq : ℕ → ℝ) (N : ℕ) :
    Set (Config N) :=
  {Z0 : Config N |
    pathVN (S N) f W .mixture (tSeq N) Z0 ≤
      (1 / 1000 : ℝ) * Real.log (N : ℝ)}


end

end RieszChaos
