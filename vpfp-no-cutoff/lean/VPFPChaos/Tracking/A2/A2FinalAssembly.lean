module

public import VPFPChaos.Tracking.A2.MeasurableAssembly
public import VPFPChaos.Tracking.A2.A2MeasurableLr

/-!
# A2: final assembly from the two remaining analytic inputs

This instantiates the measurable-extension parameter of
`trkA2All_of_weak_near2_of_measurable` with the independently proved theorem
`trkA2_duality_measurable_r`.  The remaining inputs are exactly the uniform weak
`(1,1)` estimate and the uniform strong `L^p` estimate on `3/2 ≤ p < 2`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A2

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology Pointwise
open VPFPChaos.Tracking.Interface

/-- Exact `Interface.trkA2All` from uniform weak `(1,1)` and the uniform strong
`L^p` bound near the `L²` endpoint. -/
theorem trkA2All_of_weak_near2
    (hweak : ∀ (φ : Pos → ℝ), trkA2_Mollifier φ →
      ∃ A₁ : ℝ, 0 ≤ A₁ ∧
        ∀ a : ℝ, 0 < a → trkA2_WeakType11 (trkA2_DKQ φ a) A₁)
    (hnear2 : ∀ (φ : Pos → ℝ), trkA2_Mollifier φ →
      ∃ E : ℝ, 0 < E ∧
        ∀ (a p : ℝ), 0 < a → 3 / 2 ≤ p → p < 2 →
          ∀ G : Pos → Pos, ContDiff ℝ 1 G → HasCompactSupport G →
            trkA2_lp p (trkA2_DKQ φ a G) ≤ ENNReal.ofReal E * trkA2_lp p G) :
    VPFPChaos.Tracking.Interface.trkA2All :=
  trkA2All_of_weak_near2_of_measurable hweak hnear2
    (fun φ hφ {a p r} ha hp1 hr2 hp_eq {B} hB hstrong Q hQ =>
      trkA2_duality_measurable_r hφ ha hp1 hr2 hp_eq hB hstrong hQ)

end VPFPChaos.Tracking.A2
