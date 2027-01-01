module

public import VPFPChaos.Tracking.A2.Near2Part3
public import VPFPChaos.Tracking.A2.A2FinalAssembly
public import VPFPChaos.Tracking.A2.Weak11

/-!
# A2: exact `Interface.trkA2All` from the verified near-`L²` estimate

This file combines the verified uniform near-`L²` estimate
`trkA2_hnear2_uniform` with the accepted final assembly
`trkA2All_of_weak_near2` and the unconditional weak `(1,1)` estimate
`trkA2_weak11_uniform`, and exports the frozen `Interface.trkA2All` with standard
axioms only.
-/

@[expose] public section

noncomputable section

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology Pointwise

namespace VPFPChaos.Tracking.A2

open VPFPChaos.Tracking.Interface

/-- Final assembly of `Interface.trkA2All` from the single uniform strong-`L^p`
estimate near `p = 2`; the weak `(1,1)` input is discharged internally. -/
theorem trkA2All_of_near2_final
    (hnear2 : ∀ (φ : Pos → ℝ), trkA2_Mollifier φ →
      ∃ E : ℝ, 0 < E ∧
        ∀ (a p : ℝ), 0 < a → 3 / 2 ≤ p → p < 2 →
          ∀ G : Pos → Pos, ContDiff ℝ 1 G → HasCompactSupport G →
            trkA2_lp p (trkA2_DKQ φ a G) ≤ ENNReal.ofReal E * trkA2_lp p G) :
    VPFPChaos.Tracking.Interface.trkA2All := by
  refine trkA2All_of_weak_near2 ?_ hnear2
  intro φ hφ
  obtain ⟨A, hApos, hA⟩ := trkA2_weak11_uniform hφ
  exact ⟨A, le_of_lt hApos, hA⟩

/-- Exact frozen `Interface.trkA2All`, now unconditional. -/
theorem trkA2All_exact : VPFPChaos.Tracking.Interface.trkA2All :=
  trkA2All_of_near2_final (fun φ hφ => trkA2_hnear2_uniform (φ := φ) hφ)

end VPFPChaos.Tracking.A2

#print axioms VPFPChaos.Tracking.A2.trkA2All_exact
