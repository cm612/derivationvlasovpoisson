module

public import VPFPChaos.Tracking.X2.AnalyticParts
public import VPFPChaos.Tracking.X2.DCompTailExp

/-!
# X2: unconditional closure of block X2 through the analytic route

The two analytic martingale part bounds combined with the previously proved
component, row, reference-speed, `Z_*` and omega-tail bounds close
`trkX2All` without the mesh-adaptedness hypotheses.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos.Tracking.Interface MeasureTheory ProbabilityTheory Set Classical
open scoped NNReal ENNReal

/-- The component-tail ratio is at most `1/2` at `c = 1` when `C0 ≤ 0`. -/
lemma trkX2_compTailRatio_le_half_of_C0_nonpos {C0 κ : ℝ} (hC0 : C0 ≤ 0) :
    trkX2_compTailRatio C0 κ 1 ≤ 1 / 2 := by
  unfold trkX2_compTailRatio trkX2_edgeLeafConst
  have hv : 0 ≤ trkX2_velInt κ := trkX2_velInt_nonneg κ
  have hpi : 0 ≤ 4 * Real.pi / 3 := by positivity
  have h1 : C0 * trkX2_velInt κ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC0 hv
  have h2 : C0 * trkX2_velInt κ * (4 * Real.pi / 3) ≤ 0 := by
    have := mul_le_mul_of_nonneg_right h1 hpi
    simpa using this
  have h3 : C0 * trkX2_velInt κ * (4 * Real.pi / 3) * (1 : ℝ) ^ 3 ≤ 0 := by
    simpa using h2
  have h4 : 2 * Real.exp 1 * (C0 * trkX2_velInt κ * (4 * Real.pi / 3) * (1 : ℝ) ^ 3) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) h3
  norm_num at h4 ⊢
  linarith

/-- Unconditional closure of block X2 by the analytic martingale bounds. -/
theorem trkX2All_proved : trkX2All := by
  apply trkX2All_of_martingaleParts
  intro T C0 m κ hT hm hκ
  by_cases hC0pos : 0 < C0
  · obtain ⟨c0, hc0pos, hc0le, hρ⟩ := trkX2_exists_compTailRatio_le_half hC0pos hκ
    refine ⟨c0, hc0pos, 1, by norm_num, ?_, ?_, ?_⟩
    · exact hρ c0 hc0pos le_rfl
    · exact trkX2PartBound_four_analytic T C0 m κ c0 1
    · exact trkX2PartBound_five_analytic T C0 m κ c0 1
  · have hC0le : C0 ≤ 0 := le_of_not_gt hC0pos
    refine ⟨1, by norm_num, 1, by norm_num, ?_, ?_, ?_⟩
    · exact trkX2_compTailRatio_le_half_of_C0_nonpos hC0le
    · exact trkX2PartBound_four_analytic T C0 m κ 1 1
    · exact trkX2PartBound_five_analytic T C0 m κ 1 1

end VPFPChaos.Tracking.X2
