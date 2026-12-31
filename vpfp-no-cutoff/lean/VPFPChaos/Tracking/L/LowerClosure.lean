module
public import VPFPChaos.Tracking.L.TimeZeroReduction
public import VPFPChaos.Tracking.M7.LowerClaim

/-!
# Block L: exact `TrackLowerClaim` from a uniform spatial-density bound

This wrapper composes `trkL_cont_all_of_uniform_density` with the already proved conditional
assembly `trkM7_trackLowerClaim_of_continuity`.  It exhibits the remaining obligation for
the exact frozen `TrackLowerClaim` as the single uniform spatial-density input: for every
`IsData`, there are `M ≥ 0` and a density bound `trkL_densityBoundedBy M` for the reference
spatial laws `trkL_refSpatialLaw fIn W γ s` on `[0,T]`.
-/

@[expose] public section

namespace VPFPChaos.Tracking

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

/-- **Exact frozen `TrackLowerClaim`** from the uniform reference spatial-density bound. -/
theorem trkL_trackLowerClaim_of_uniform_density
    (hdens_all : ∀ (T C₀ m κ : ℝ), 0 < T → 3 < m → 0 < κ →
      ∀ (ν : ℝ) (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
        (E : ℝ → Pos → Pos) (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
        IsData T C₀ m κ ν fIn W E γ →
        ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc (0 : ℝ) T,
          trkL_densityBoundedBy M (trkL_refSpatialLaw fIn W γ s)) :
    TrackLowerClaim :=
  M7.trkM7_trackLowerClaim_of_continuity (trkL_cont_all_of_uniform_density hdens_all)

end VPFPChaos.Tracking
