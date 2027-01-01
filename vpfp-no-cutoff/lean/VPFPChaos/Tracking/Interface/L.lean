module

public import VPFPChaos.Tracking.Statements

/-!
# Interface L: lower bound in `eq:track` and infinite moment of order `3/2`

This file states the target of block L of `PLAN.md` (frozen TeX lines 807--824) as the
proposition `trkLAll : Prop`.  The target is exactly the frozen claim `TrackLowerClaim`:
for every `p` with `0 < p < 3/2` there is a positive constant `c`, depending only on
`T, C₀, m, κ, p`, such that for every `N ≥ 2`, every `0 ≤ ν ≤ 1`, every datum
`(fIn, W, E, γ)` satisfying `IsData`, and every solution `Z` of `Solves`,
`lpNorm (sampleLaw N fIn W) p (trackSup 1 T Z γ) ≥ c N^{-1/3}`, and the moment of order
`3/2` of `trackSup 1 T Z γ` is `⊤`.

There are no proofs in this interface file.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Interface

open VPFPChaos.Tracking

/-- **Block L.** The paper's `T4` (`eq:track` lower bound for every `0 < p < 3/2` and
infinitely many moments of order `3/2`), verbatim from the frozen `TrackLowerClaim`. -/
def trkLAll : Prop :=
  TrackLowerClaim

end VPFPChaos.Tracking.Interface
