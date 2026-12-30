module

public import RieszChaos.ProofsB.Cut.CutMicroEnd
public import RieszChaos.ProofsB.Mid.MidTruncCalculus

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Filter Set
open scoped ENNReal

/-- Spending a 1/200 loss in the 64th norm leaves 0.15 in the residual. -/
theorem cut_clip_budget (D : CutTrial) {N : ℕ} (hN : 1 ≤ N)
    {η δ C A B : ℝ} (hη : 0 < η) (hc : 0 ≤ C) (_ha : 0 ≤ A) (hb : 0 ≤ B) :
    let U := fun x : ℝ => if (D.row.d : ℝ) = 0 then S11.transcostHscale D.row N else (N : ℝ)^(-x)
    C * (N : ℝ)^η * U δ + B * A^32 * (N : ℝ)^(32 * (1/200 : ℝ) - 31/100) ≤
      (C + B * A^32) * (N : ℝ)^η * U (min δ (1/10)) := by
  intro U
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hU : U δ ≤ U (min δ (1/10)) := by
    unfold U
    split
    · exact le_rfl
    · exact Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg (min_le_left _ _))
  have hpow : (N : ℝ)^(32 * (1/200 : ℝ) - 31/100) ≤ U (min δ (1/10)) := by
    unfold U S11.transcostHscale
    split
    · apply le_trans (b := (1 : ℝ))
      · exact Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)
      · have H := Real.rpow_le_rpow_of_nonpos (signH_pos'' D.row hN)
          (signH_le_one'' D.row D.hrow hN) (by norm_num : -(1/2 : ℝ) ≤ 0)
        simpa using H
    · exact Real.rpow_le_rpow_of_exponent_le hn (by linarith [min_le_right δ (1/10 : ℝ)])
  rw [add_mul, add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left hU (by positivity)) ?_
  rw [mul_assoc (B * A^32)]
  exact mul_le_mul_of_nonneg_left
    (hpow.trans (le_mul_of_one_le_left (le_trans (by positivity) hpow)
      (Real.one_le_rpow hn hη.le))) (by positivity)

end RieszChaos.ProofsB
