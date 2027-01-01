module

public import VPFPChaos.Tracking.H3.H3InitialZeroAux

/-!
# Block H3: the retained-set predicate on the first `k` positions
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- The retained set for the first `k` positions used in the `α = 0` estimate. -/
noncomputable def trkH3_init0_retS (N : ℕ) (M0 : ℝ) (k : ℕ) : Set (Fin k → Phase) :=
  {z | trkH3_init0_retainedOK N M0 (fun i => (z i).1)}

end VPFPChaos.Tracking.H3
