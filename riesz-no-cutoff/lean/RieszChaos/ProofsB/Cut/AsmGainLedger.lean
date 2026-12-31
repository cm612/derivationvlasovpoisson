module

public import RieszChaos.ProofsB.Cut.AsmPairScale
public import RieszChaos.ProofsB.Cut.SwcScale

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Filter Set S11

/-- The transport and Newton switch costs both fit at the E6b scale. -/
theorem cut_asm_transport_switch_gain (r : ScalesRow) (hr : IsSignScaleRow r)
    (hT : ∀ᶠ N : ℕ in atTop, transcostBound r N ≤
      5*transcostHscale r N*lengthScale (1/1250:ℝ) N) :
    ∀ᶠ N : ℕ in atTop,
      transcostBound r N ≤ 5*cut_asm_gain_scale r N ∧
      cut_swc_scale r N ≤ 3*cut_asm_gain_scale r N := by
  filter_upwards [eventually_ge_atTop (1:ℕ),hT] with N hN hT
  have hx : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hbase : transcostHscale r N * (N : ℝ)^(-(1:ℝ)/1250) ≤ cut_asm_gain_scale r N := by
    by_cases hd : (r.d:ℝ) = 0
    · unfold cut_asm_gain_scale
      rw [ite_eq_left hd]
      apply mul_le_of_le_one_right
      · unfold transcostHscale
        rw [ite_eq_left hd]
        exact Real.rpow_nonneg (signH_pos r hN).le _
      · exact Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
    · unfold cut_asm_gain_scale transcostHscale
      rw [ite_eq_right hd,ite_eq_right hd,one_mul]
      exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  refine ⟨hT.trans ?_,(cut_swc_scale_gain r hr hN).trans ?_⟩
  · rw [lengthScale,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [show -(1/1250:ℝ) = -1/1250 by ring]
    exact hbase
  · rw [mul_assoc]
    simpa only [mul_comm ((N : ℝ)^(-(1:ℝ)/1250))] using
      mul_le_mul_of_nonneg_left hbase (by norm_num : (0:ℝ) ≤ 3)

end RieszChaos.ProofsB
