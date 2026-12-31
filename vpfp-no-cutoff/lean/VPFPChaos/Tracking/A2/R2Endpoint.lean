module

public import VPFPChaos.Tracking.A2.L2Extension
public import VPFPChaos.Tracking.Interface.A2

/-!
# A2: the unconditional `r = 2` endpoint and conditional assembly of `trkA2All`

The `L²` endpoint of the second Riesz transform is already unconditional for every
measurable field (`trkA2_l2_bound_measurable`).  We record it in the exact shape needed
by `Interface.trkA2All`, with the constant written as `C * 2`, and then combine it
with an explicit all-measurable `r > 2` linear-in-`r` estimate to obtain the complete
`Interface.trkA2All` statement.  In particular this isolates the `r = 2` case and the
constant bookkeeping from the remaining analytic estimate for `r > 2`.
-/

@[expose] public section

noncomputable section

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology Pointwise

namespace VPFPChaos.Tracking.A2

open VPFPChaos.Tracking.Interface

/-- The unconditional `r = 2` endpoint in the linear-in-`r` shape:
`‖DK_a * Q‖₂ ≤ 4π ‖Q‖₂ = (2π * 2) ‖Q‖₂` for every measurable field `Q`. -/
theorem trkA2_r2_linearBound (φ : Pos → ℝ) (hφ : trkA2_Mollifier φ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a : ℝ), 0 < a → ∀ (Q : Pos → Pos), Measurable Q →
        trkA2_lp 2 (trkA2_DKQ φ a Q) ≤
          ENNReal.ofReal (C * 2) * trkA2_lp 2 Q := by
  refine ⟨2 * Real.pi, by positivity, ?_⟩
  intro a ha Q hQ
  have h := trkA2_l2_bound_measurable hφ ha Q hQ
  have heq : (2 * Real.pi) * 2 = 4 * Real.pi := by ring
  rw [heq]
  exact h

/-- Conditional assembly of `Interface.trkA2All`: if the all-measurable `L^r` estimate
for every `r > 2` is available with a constant `D * r`, then adjoining the
unconditional `r = 2` bound gives the full interface statement. -/
theorem trkA2All_of_gt2_linear
    (hgt2 : ∀ (φ : Pos → ℝ), trkA2_Mollifier φ →
      ∃ D : ℝ, 0 < D ∧
        ∀ (a r : ℝ), 0 < a → 2 < r →
          ∀ (Q : Pos → Pos), Measurable Q →
            trkA2_lp r (trkA2_DKQ φ a Q) ≤
              ENNReal.ofReal (D * r) * trkA2_lp r Q) :
    VPFPChaos.Tracking.Interface.trkA2All := by
  intro φ hφ
  obtain ⟨D, hDpos, hD⟩ := hgt2 φ hφ
  let C : ℝ := max D (2 * Real.pi)
  have hCpos : 0 < C := lt_of_lt_of_le hDpos (le_max_left D (2 * Real.pi))
  refine ⟨C, hCpos, ?_⟩
  intro a r ha hr2 Q hQ
  have hDleC : D ≤ C := le_max_left D (2 * Real.pi)
  have h2pileC : 2 * Real.pi ≤ C := le_max_right D (2 * Real.pi)
  by_cases hr : r = 2
  · subst hr
    have hbound := trkA2_l2_bound_measurable hφ ha Q hQ
    have hconst : ENNReal.ofReal (4 * Real.pi) ≤
        ENNReal.ofReal (C * (2 : ℝ)) := by
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith [h2pileC]
    calc trkA2_lp (2 : ℝ) (trkA2_DKQ φ a Q)
        ≤ ENNReal.ofReal (4 * Real.pi) * trkA2_lp (2 : ℝ) Q := hbound
      _ ≤ ENNReal.ofReal (C * (2 : ℝ)) * trkA2_lp (2 : ℝ) Q :=
          by gcongr
  · have hrgt : 2 < r := lt_of_le_of_ne hr2 (Ne.symm hr)
    have hbound := hD a r ha hrgt Q hQ
    have hconst : ENNReal.ofReal (D * r) ≤ ENNReal.ofReal (C * r) := by
      refine ENNReal.ofReal_le_ofReal ?_
      exact mul_le_mul_of_nonneg_right hDleC (by linarith)
    calc trkA2_lp r (trkA2_DKQ φ a Q)
        ≤ ENNReal.ofReal (D * r) * trkA2_lp r Q := hbound
      _ ≤ ENNReal.ofReal (C * r) * trkA2_lp r Q :=
          by gcongr

end VPFPChaos.Tracking.A2
