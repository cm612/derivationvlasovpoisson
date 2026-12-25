module

public import RieszChaos.ProofsB.S2.S2Uniform
public import RieszChaos.ProofsB.S1.Pointwise

/-!
# Uniform support bound for `Q_l - K`

On the support of `Q_l - K`, both `Q_l` and `K` are controlled by `|Y|^{-α}`
with a constant independent of `N` and `lval`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace Matrix BigOperators ContDiff

namespace RieszChaos

/-- Uniform bound
`‖Q_l(Y,W) - K(Y)‖ ≤ C |Y|^{-α} 1_{|Y| ≤ 2 B_l(W)}`. -/
lemma s2_Q_sub_kernel_uniform {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) (row : ScalesRow) (hd : (row.d : ℝ) < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {N : ℕ}, 1 ≤ N → ∀ {lval : ℝ}, 0 < lval → lval ≤ signH row N →
        ∀ (Y W : Pos),
          ‖predictionQ α χ row N lval Y W - rieszKernel α Y‖ ≤
            C * ‖Y‖ ^ (-α) *
              (if ‖Y‖ ≤ 2 * predictionRadius row N lval W then (1 : ℝ) else 0) := by
  obtain ⟨Ctr, hCtr0, hCtr⟩ := s2_predictionQ_transition_uniform hα hχ row hd
  have hαpos : 0 < α := hα.pos
  refine ⟨Ctr + 1, by positivity, ?_⟩
  intro N hN lval hl hlh Y W
  have hBpos : 0 < predictionRadius row N lval W := predictionRadius_pos row hN hl W
  by_cases hY2 : ‖Y‖ ≤ 2 * predictionRadius row N lval W
  · rw [if_pos hY2, mul_one]
    by_cases hBY : predictionRadius row N lval W ≤ ‖Y‖
    · have hYpos : 0 < ‖Y‖ := lt_of_lt_of_le hBpos hBY
      have hYne : Y ≠ 0 := norm_pos_iff.mp hYpos
      have hQ := hCtr hN hl hlh Y W hBY hY2
      have hsharp := sharp_to_norm_bound hαpos hBpos hBY
      have hK : ‖rieszKernel α Y‖ = ‖Y‖ ^ (-α) := norm_rieszKernel α hYne
      have htri := norm_sub_le (predictionQ α χ row N lval Y W) (rieszKernel α Y)
      have hpow0 : 0 ≤ ‖Y‖ ^ (-α) := Real.rpow_nonneg (norm_nonneg Y) _
      calc ‖predictionQ α χ row N lval Y W - rieszKernel α Y‖
          ≤ ‖predictionQ α χ row N lval Y W‖ + ‖rieszKernel α Y‖ := htri
        _ ≤ Ctr * ‖Y‖ ^ (-α) + ‖Y‖ ^ (-α) := by
            rw [hK]
            refine add_le_add ?_ le_rfl
            calc ‖predictionQ α χ row N lval Y W‖
                ≤ Ctr * (predictionRadius row N lval W *
                    (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α))) := by
                  simpa [mul_assoc] using hQ
              _ ≤ Ctr * ‖Y‖ ^ (-α) := mul_le_mul_of_nonneg_left hsharp hCtr0
        _ = (Ctr + 1) * ‖Y‖ ^ (-α) := by ring
    · have hYB : ‖Y‖ ≤ predictionRadius row N lval W := le_of_lt (lt_of_not_ge hBY)
      rw [predictionQ_eq_zero_of_norm_le hχ row hN hl Y W hYB, zero_sub, norm_neg]
      by_cases hY0 : Y = 0
      · subst hY0
        have h0 : (0 : ℝ) ^ (-α) = 0 := Real.zero_rpow (by linarith : -α ≠ 0)
        simp [h0, rieszKernel_zero]
      · have hYpos : 0 < ‖Y‖ := norm_pos_iff.mpr hY0
        have hK : ‖rieszKernel α Y‖ = ‖Y‖ ^ (-α) := norm_rieszKernel α hY0
        rw [hK]
        have hpow0 : 0 ≤ ‖Y‖ ^ (-α) := Real.rpow_nonneg hYpos.le _
        nlinarith
  · rw [if_neg hY2]
    have h2BY : 2 * predictionRadius row N lval W ≤ ‖Y‖ := le_of_lt (lt_of_not_ge hY2)
    rw [predictionQ_eq_rieszKernel_of_two_mul_le hχ row hN hl Y W h2BY, sub_self, norm_zero,
      mul_zero]

end RieszChaos
