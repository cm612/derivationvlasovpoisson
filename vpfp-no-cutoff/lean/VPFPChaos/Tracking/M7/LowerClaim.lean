module

public import VPFPChaos.Tracking.M7.Assembly
public import VPFPChaos.Tracking.M7.InfiniteMoment

/-!
# Block L: the lower claim under time-zero continuity

Assembly of the `L^p` lower bound and the infinite `3/2` moment into the exact
`TrackLowerClaim` proposition, retaining the explicit time-zero continuity premise.
-/

@[expose] public section

namespace VPFPChaos.Tracking.M7

open CoulombCutoff MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

/-- **Conditional `TrackLowerClaim`.** If the reference field is continuous at time zero
along the reference trajectory, then the lower `L^p` bound and the infinite order-`3/2`
moment both hold. -/
theorem trkM7_trackLowerClaim_of_continuity
    (hcont_all : ∀ (T C₀ m κ : ℝ), 0 < T → 3 < m → 0 < κ →
      ∀ (ν : ℝ) (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
        (E : ℝ → Pos → Pos) (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
        IsData T C₀ m κ ν fIn W E γ →
        ∀ᵐ q ∂(oneLaw fIn W),
          Tendsto (fun s => E s (γ q s).1) (𝓝[>] (0 : ℝ)) (𝓝 (E 0 (q.1).1))) :
    TrackLowerClaim := by
  intro T C₀ m κ hT hm hκ
  exact And.intro
    (trkM7_trackLower_lp T C₀ m κ hT hm hκ (hcont_all T C₀ m κ hT hm hκ))
    (trkM7_trackLower_infinite T C₀ m κ hT hm hκ (hcont_all T C₀ m κ hT hm hκ))

end VPFPChaos.Tracking.M7
