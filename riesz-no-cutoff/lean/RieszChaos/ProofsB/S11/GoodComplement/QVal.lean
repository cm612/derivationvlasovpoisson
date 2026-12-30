module

public import RieszChaos.ProofsB.S3.GoodS1Uniform
public import RieszChaos.ProofsB.S11.GoodComplement.Crude3

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

noncomputable def qValConst (α : ℝ) {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) : ℝ :=
  Classical.choose (predictionQ_norm_le_bracket_uniform hα hχ)

lemma qValConst_nonneg (α : ℝ) {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) : 0 ≤ qValConst α hα hχ :=
  (Classical.choose_spec (predictionQ_norm_le_bracket_uniform hα hχ)).1

lemma norm_predictionQ_le_qValConst (α : ℝ) {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N) (Y W : Pos) :
    ‖predictionQ α χ row N lval Y W‖ ≤
      qValConst α hα hχ * (predictionRadius row N lval W + ‖Y‖) ^ (-α) :=
  (Classical.choose_spec (predictionQ_norm_le_bracket_uniform hα hχ)).2 row hrow hN hl hlh Y W

noncomputable def qValBound (α : ℝ) {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (row : ScalesRow) (N : ℕ) : ℝ :=
  qValConst α hα hχ * (signB row N) ^ (-α)

lemma qValBound_nonneg (α : ℝ) {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (row : ScalesRow) (N : ℕ) :
    0 ≤ qValBound α hα hχ row N := by
  unfold qValBound
  have h := qValConst_nonneg (α := α) hα hχ
  have hpow : 0 ≤ (signB row N) ^ (-α) := by
    refine Real.rpow_nonneg ?_ _
    unfold signB lengthScale
    exact Real.rpow_nonneg (Nat.cast_nonneg N) _
  positivity

lemma norm_predictionQ_le_qValBound (α : ℝ) {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    (Y W : Pos) :
    ‖predictionQ α χ row N (signB row N) Y W‖ ≤ qValBound α hα hχ row N := by
  have hBpos : 0 < signB row N := signB_pos' row hN
  have hBle : signB row N ≤ signH row N := (signBPrime_le_signB_le_signH row hrow hN).2
  have hBge : signB row N ≤ predictionRadius row N (signB row N) W :=
    predictionRadius_ge_lval row (predictionRow_d_lt_one row hrow) hN hBpos hBle W
  have hbase_ge : signB row N ≤ predictionRadius row N (signB row N) W + ‖Y‖ := by
    have := norm_nonneg Y; linarith
  have hpowle : (predictionRadius row N (signB row N) W + ‖Y‖) ^ (-α) ≤
      (signB row N) ^ (-α) :=
    Real.rpow_le_rpow_of_nonpos hBpos hbase_ge (by linarith [hα.pos])
  calc ‖predictionQ α χ row N (signB row N) Y W‖
      ≤ qValConst α hα hχ * (predictionRadius row N (signB row N) W + ‖Y‖) ^ (-α) :=
        norm_predictionQ_le_qValConst α hα hχ hrow hN hBpos hBle Y W
    _ ≤ qValConst α hα hχ * (signB row N) ^ (-α) :=
        mul_le_mul_of_nonneg_left hpowle (qValConst_nonneg α hα hχ)
    _ = qValBound α hα hχ row N := rfl

end RieszChaos.ProofsB.S11
