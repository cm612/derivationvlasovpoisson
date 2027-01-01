module

public import VPFPChaos.Tracking.RefData
public import VPFPChaos.Tracking.Interface.H4

/-!
# P3 support for H2--H4: consequences of the repaired `Backward` bounds

The repaired `trkP3_Backward` predicate carries uniform bounds for `u` and `G = ∇_v u`
on `[0,t] × Phase`.  This file records the immediate consequences used downstream:
the uniform bound of `trkH4_U Gfun s = sSup (range fun z => ‖Gfun s z‖)` and the
boundedness of `u` on time slices.
-/

@[expose] public section

namespace VPFPChaos.Tracking.P3

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- A uniform bound of `G` on `[0,t] × Phase` bounds `trkH4_U Gfun s` for all
`s ∈ [0,t]`. -/
lemma trkP3_backward_U_le {ν t : ℝ} {E : ℝ → Pos → Pos} {u : ℝ → Phase → ℝ}
    {Gfun : ℝ → Phase → Pos} (hB : trkP3_Backward ν t E u Gfun) (ht0 : 0 ≤ t) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc (0 : ℝ) t, trkH4_U Gfun s ≤ M := by
  obtain ⟨M, hM⟩ := hB.grad_bounded
  have hMnn : 0 ≤ M := (norm_nonneg (Gfun 0 0)).trans (hM 0 ⟨le_rfl, ht0⟩ 0)
  refine ⟨M, hMnn, fun s hs => ?_⟩
  unfold trkH4_U
  exact Real.sSup_le (fun y hy => by
    rcases hy with ⟨z, rfl⟩
    exact hM s hs z) hMnn

end VPFPChaos.Tracking.P3
