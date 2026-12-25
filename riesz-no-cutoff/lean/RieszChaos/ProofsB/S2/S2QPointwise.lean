module

public import RieszChaos.ProofsB.S1.Pointwise
public import RieszChaos.ProofsB.S1.CurlSupport
public import RieszChaos.ProofsB.S2.S2Scale
public import RieszChaos.ProofsB.S2.S2Defs
public import RieszChaos.Setting.Prelude
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace RieszChaos

/-- Pointwise bound for `Q_l` on the region `B ≤ |Y| ≤ 1`: it is no larger
than `C |Y|^{-(2-d)}`. -/
lemma s2_predictionQ_norm_le_low {α : ℝ} (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hd2 : (row.d : ℝ) ≤ 2 - α) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval < signH row N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y W : Pos),
      ‖Y‖ ≤ 1 →
      ‖predictionQ α χ row N lval Y W‖ ≤ C * ‖Y‖ ^ (-(2 - (row.d : ℝ))) := by
  have hd1 : (row.d : ℝ) < 1 := by
    have := (s2_row_d_nonneg_and_lt_half hrow).2; linarith
  obtain ⟨C, hC0, hC⟩ := predictionQ_norm_le hα hχ row hd1 hN hl hlh.le
  refine ⟨C, hC0, fun Y W hY1 => ?_⟩
  by_cases hY0 : Y = 0
  · subst hY0
    -- at `Y = 0` the RHS is `0` because the exponent is negative
    have hneg : -(2 - (row.d : ℝ)) < 0 := by linarith [s2_row_d_nonneg_and_lt_half hrow |>.1]
    have h0 := hC 0 W
    rw [norm_zero] at h0 ⊢
    have h0pow : (0 : ℝ) ^ (-α) = 0 := Real.zero_rpow (by linarith [hα.pos] : -α ≠ 0)
    rw [h0pow, mul_zero] at h0
    have hrhs0 : (0 : ℝ) ^ (-(2 - (row.d : ℝ))) = 0 := Real.zero_rpow hneg.ne
    rw [hrhs0, mul_zero]
    exact h0
  · have hYpos : 0 < ‖Y‖ := norm_pos_iff.mpr hY0
    have hpow_le : ‖Y‖ ^ (-α) ≤ ‖Y‖ ^ (-(2 - (row.d : ℝ))) := by
      have hbase1 : ‖Y‖ ≤ 1 := hY1
      have hle1 : 0 < ‖Y‖ := hYpos
      have hexp : -(2 - (row.d : ℝ)) ≤ -α := by linarith
      -- for base ≤ 1, larger exponent gives smaller value; here `-α` is larger
      have h := Real.rpow_le_rpow_of_exponent_ge hle1 hbase1 hexp
      -- h : ‖Y‖^(-α) ≤ ‖Y‖^(-(2-d))
      exact h
    calc ‖predictionQ α χ row N lval Y W‖ ≤ C * ‖Y‖ ^ (-α) := hC Y W
      _ ≤ C * ‖Y‖ ^ (-(2 - (row.d : ℝ))) :=
          mul_le_mul_of_nonneg_left hpow_le hC0

/-- Pointwise bound for `Q_l` in the transition region: for `B ≤ |Y| ≤ 2B ≤ 1`
the difference with `K` is `O(|Y|^{-(2-d)})`. -/
lemma s2_predictionQ_sub_kernel_le_low {α : ℝ} (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hd2 : (row.d : ℝ) ≤ 2 - α) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval < signH row N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y W : Pos),
      predictionRadius row N lval W ≤ ‖Y‖ → ‖Y‖ ≤ 1 →
      ‖predictionQ α χ row N lval Y W - rieszKernel α Y‖ ≤
        C * ‖Y‖ ^ (-(2 - (row.d : ℝ))) := by
  have hd1 : (row.d : ℝ) < 1 := by
    have := (s2_row_d_nonneg_and_lt_half hrow).2; linarith
  obtain ⟨Cq, hCq0, hCq⟩ := predictionQ_norm_le hα hχ row hd1 hN hl hlh.le
  refine ⟨Cq + 1, by positivity, fun Y W hBY hY1 => ?_⟩
  have hY0 : Y ≠ 0 := by
    intro hYzero
    rw [hYzero, norm_zero] at hBY
    have hBpos : 0 < predictionRadius row N lval W := predictionRadius_pos row hN hl W
    linarith
  have hYpos : 0 < ‖Y‖ := norm_pos_iff.mpr hY0
  by_cases h2 : 2 * predictionRadius row N lval W ≤ ‖Y‖
  · rw [predictionQ_eq_rieszKernel_of_two_mul_le hχ row hN hl Y W h2, sub_self, norm_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg Y) _)
  · have hY2B : ‖Y‖ ≤ 2 * predictionRadius row N lval W := le_of_lt (lt_of_not_ge h2)
    have hK := norm_rieszKernel α hY0
    have hαpos : 0 < α := hα.pos
    have hKbound : ‖rieszKernel α Y‖ ≤ ‖Y‖ ^ (-(2 - (row.d : ℝ))) := by
      rw [hK]
      have hexp : -(2 - (row.d : ℝ)) ≤ -α := by linarith
      exact Real.rpow_le_rpow_of_exponent_ge hYpos hY1 hexp
    have hKle : ‖predictionQ α χ row N lval Y W‖ ≤
        Cq * ‖Y‖ ^ (-(2 - (row.d : ℝ))) := by
      calc ‖predictionQ α χ row N lval Y W‖ ≤ Cq * ‖Y‖ ^ (-α) := hCq Y W
        _ ≤ Cq * ‖Y‖ ^ (-(2 - (row.d : ℝ))) := by
            have hexp : -(2 - (row.d : ℝ)) ≤ -α := by linarith
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_ge hYpos hY1 hexp) hCq0
    have hpow_nonneg : 0 ≤ ‖Y‖ ^ (-(2 - (row.d : ℝ))) :=
      Real.rpow_nonneg (norm_nonneg Y) _
    have htri := norm_sub_le (predictionQ α χ row N lval Y W) (rieszKernel α Y)
    calc ‖predictionQ α χ row N lval Y W - rieszKernel α Y‖
        ≤ ‖predictionQ α χ row N lval Y W‖ + ‖rieszKernel α Y‖ := htri
      _ ≤ Cq * ‖Y‖ ^ (-(2 - (row.d : ℝ))) + ‖Y‖ ^ (-(2 - (row.d : ℝ))) :=
          add_le_add hKle hKbound
      _ = (Cq + 1) * ‖Y‖ ^ (-(2 - (row.d : ℝ))) := by ring

/-- For `|Y| ≤ 1`, the Riesz kernel is bounded by `|Y|^{-(2-d)}`. -/
lemma s2_rieszKernel_norm_le_pow {α : ℝ} (hα : IsRieszExponent α)
    {row : ScalesRow} (hrow : IsSignScaleRow row) (hd2 : (row.d : ℝ) ≤ 2 - α)
    (Y : Pos) (hY1 : ‖Y‖ ≤ 1) :
    ‖rieszKernel α Y‖ ≤ ‖Y‖ ^ (-(2 - (row.d : ℝ))) := by
  by_cases hY0 : Y = 0
  · subst hY0
    simp only [norm_zero, rieszKernel_zero]
    have hne : -(2 - (row.d : ℝ)) ≠ 0 := by
      have hd := s2_row_d_nonneg_and_lt_half hrow; linarith [hd.1, hd.2]
    rw [Real.zero_rpow hne]
  · have hYpos : 0 < ‖Y‖ := norm_pos_iff.mpr hY0
    rw [norm_rieszKernel α hY0]
    have hαpos : 0 < α := hα.pos
    exact Real.rpow_le_rpow_of_exponent_ge hYpos hY1 (by linarith)

/-- Pointwise bound for the difference `Q_l - K` in the supported region
`|Y| ≤ 2 B_l(W) ≤ 1`. -/
lemma s2_predictionQ_sub_kernel_support_bound {α : ℝ} (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hd2 : (row.d : ℝ) ≤ 2 - α) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval < signH row N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y W : Pos), 2 * predictionRadius row N lval W ≤ 1 →
      ‖predictionQ α χ row N lval Y W - rieszKernel α Y‖ ≤
        C * ‖Y‖ ^ (-(2 - (row.d : ℝ))) *
          (if ‖Y‖ ≤ 2 * predictionRadius row N lval W then (1 : ℝ) else 0) := by
  obtain ⟨Cq, hCq0, hCq⟩ := s2_predictionQ_norm_le_low hα hχ hrow hd2 hN hl hlh
  obtain ⟨Cd, hCd0, hCd⟩ := s2_predictionQ_sub_kernel_le_low hα hχ hrow hd2 hN hl hlh
  refine ⟨Cq + Cd + 1, by positivity, fun Y W h2B1 => ?_⟩
  have hCge : Cq + Cd + 1 ≥ 1 := by linarith
  by_cases hY2B : ‖Y‖ ≤ 2 * predictionRadius row N lval W
  · rw [if_pos hY2B, mul_one]
    have hY1 : ‖Y‖ ≤ 1 := le_trans hY2B h2B1
    have hpow_nonneg : 0 ≤ ‖Y‖ ^ (-(2 - (row.d : ℝ))) :=
      Real.rpow_nonneg (norm_nonneg Y) _
    by_cases hYB : predictionRadius row N lval W ≤ ‖Y‖
    · have h1 := hCd Y W hYB hY1
      nlinarith [h1, hpow_nonneg, hCq0, hCd0]
    · have hYB' : ‖Y‖ ≤ predictionRadius row N lval W := le_of_lt (lt_of_not_ge hYB)
      rw [predictionQ_eq_zero_of_norm_le hχ row hN hl Y W hYB', zero_sub, norm_neg]
      have hK := s2_rieszKernel_norm_le_pow hα hrow hd2 Y hY1
      nlinarith [hK, hpow_nonneg]
  · rw [if_neg hY2B]
    have h2 : 2 * predictionRadius row N lval W ≤ ‖Y‖ := le_of_lt (lt_of_not_ge hY2B)
    rw [predictionQ_eq_rieszKernel_of_two_mul_le hχ row hN hl Y W h2, sub_self, norm_zero,
      mul_zero]

/-- Pointwise bound for `Q_l` with the lower support cutoff `B ≤ |Y|`, for
`|Y| ≤ 1`. -/
lemma s2_predictionQ_norm_le_cutoff {α : ℝ} (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hd2 : (row.d : ℝ) ≤ 2 - α) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval < signH row N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y W : Pos), ‖Y‖ ≤ 1 →
      ‖predictionQ α χ row N lval Y W‖ ≤
        C * ‖Y‖ ^ (-(2 - (row.d : ℝ))) *
          (if predictionRadius row N lval W ≤ ‖Y‖ then (1 : ℝ) else 0) := by
  obtain ⟨Cq, hCq0, hCq⟩ := s2_predictionQ_norm_le_low hα hχ hrow hd2 hN hl hlh
  refine ⟨Cq, hCq0, fun Y W hY1 => ?_⟩
  by_cases hB : predictionRadius row N lval W ≤ ‖Y‖
  · rw [if_pos hB, mul_one]
    exact hCq Y W hY1
  · rw [if_neg hB]
    have hYB : ‖Y‖ ≤ predictionRadius row N lval W := le_of_lt (lt_of_not_ge hB)
    rw [predictionQ_eq_zero_of_norm_le hχ row hN hl Y W hYB, norm_zero, mul_zero]

end RieszChaos
