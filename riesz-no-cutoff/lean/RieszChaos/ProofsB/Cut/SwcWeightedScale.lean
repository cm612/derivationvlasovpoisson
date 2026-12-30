module

public import RieszChaos.ProofsB.S11.Weighted.Weighted
public import RieszChaos.ProofsB.S11.Weighted.WeightedTerms
public import RieszChaos.ProofsB.S11.Weighted.WeightedL
public import RieszChaos.ProofsB.S11.Weighted.WeightedLe

@[expose] public section
namespace RieszChaos.ProofsB

open S11 MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 450000 in
/-- The k2 dyadic force sum has the same offset bound on both sign rows,
including at d = 0. -/
theorem cut_swc_weighted_k2_scale {d : ℝ} (hd : 0 ≤ d) (hd₁ : d < 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ a R u : ℝ, 0 < a → a ≤ R → 2*R < 1 → 0 < u → u < 1 →
        (∑' m : ℕ, (a + (2*R) * (1/2 : ℝ)^(m+1))^(-(2-d)) *
          ∑' q : ℕ, spatialSummand d ((2*R) * (1/2 : ℝ)^m) u q) ≤
        C * R^d * (a+u)^(-1+d) := by
  let L := spatialShellConstant d * (shiftCutConst (2-d) + shiftTailConst d (2-d)) * (2:ℝ)^d
  let U := spatialShellConstant d * shiftCutConst (2-d) * (2:ℝ)^d
  have hsp := spatialShellConstant_nonneg hd hd₁
  have hcut := shiftCutConst_nonneg (show 0 < 2-d by linarith) (show 2-d < 3 by linarith)
  have htail := shiftTailConst_nonneg (show -1 < d by linarith) (show 1+d < 2-d by linarith)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨max L U * (2:ℝ)^(1-d), by positivity, ?_⟩
  intro a R u ha haR hR1 hu hu1
  have hR : 0 < R := ha.trans_le haR
  have hC : 0 ≤ max L U := hL.trans (le_max_left _ _)
  let F := R^d * (max a u)^(-1+d)
  have hF : 0 ≤ F := by positivity
  have hseries : (∑' m : ℕ, (a + (2*R) * (1/2 : ℝ)^(m+1))^(-(2-d)) *
          ∑' q : ℕ, spatialSummand d ((2*R) * (1/2 : ℝ)^m) u q) ≤ max L U * F := by
    by_cases h : u ≤ 2*R
    · refine (weighted_double_sum_two_le_L hd hd₁ ha haR hR rfl hR1 hu hu1 h).trans ?_
      change L * R^d * (max a u)^(-1+d) ≤ max L U * F
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hF
    · refine (weighted_double_sum_two_le_of_L_le hd hd₁ ha haR hR rfl hR1 hu hu1 (le_of_not_ge h)).trans ?_
      change U * R^d * (max a u)^(-1+d) ≤ max L U * F
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hF
  refine hseries.trans ?_
  dsimp only [F]
  have H := max_rpow_le_target ha hu hd₁
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H (by positivity)) hC).trans_eq
    (by ring)

end RieszChaos.ProofsB
