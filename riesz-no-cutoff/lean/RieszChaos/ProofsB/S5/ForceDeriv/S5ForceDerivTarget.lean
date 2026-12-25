module

public import RieszChaos.ProofsB.S5.ForceDeriv.S5ForceDerivBounds

/-!
# Higher-order scaled force derivative input (`eq:links`)

Construction of `PredictionScaledForceDerivInput` for every finite order
`j ≥ 1` from the all-order pointwise derivative bounds of the scaled
regularised force `Q_l`.
-/

@[expose] public section

open RieszChaos MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff

namespace RieszChaos

/-- Chosen uniform constants for the higher derivatives of the scaled force. -/
noncomputable def scaledForceDerivConstant
    {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N)
    (k : ℕ) : ℝ :=
  if hk : 1 ≤ k then
    Classical.choose
      (scaledPredictionQ_iteratedFDeriv_bound hα hχ row hrow hd hdα hN hl hlh k hk)
  else 0

lemma scaledForceDerivConstant_nonneg
    {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N)
    (k : ℕ) :
    0 ≤ scaledForceDerivConstant hα hχ row hrow hd hdα hN hl hlh k := by
  unfold scaledForceDerivConstant
  split_ifs with hk
  · exact (Classical.choose_spec
      (scaledPredictionQ_iteratedFDeriv_bound hα hχ row hrow hd hdα hN hl hlh k hk)).1
  · norm_num

lemma scaledForceDerivConstant_bound
    {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N)
    (k : ℕ) (hk : 1 ≤ k) (p : Phase) :
    ‖iteratedFDeriv ℝ k
        (fun q : Phase => scaledPredictionQ α χ row N lval
          (signBPrime row N) (signH row N) q) p‖ ≤
      scaledForceDerivConstant hα hχ row hrow hd hdα hN hl hlh k *
        (signBPrime row N / lval) ^ (k - 1) * signH row N *
          predictionMScaled row N lval (signBPrime row N) (signH row N) p := by
  have hC : scaledForceDerivConstant hα hχ row hrow hd hdα hN hl hlh k =
      Classical.choose
        (scaledPredictionQ_iteratedFDeriv_bound hα hχ row hrow hd hdα hN hl hlh k hk) := by
    simp [scaledForceDerivConstant, hk]
  rw [hC]
  exact (Classical.choose_spec
    (scaledPredictionQ_iteratedFDeriv_bound hα hχ row hrow hd hdα hN hl hlh k hk)).2 p

/-- Every finite order `j ≥ 1` has the scaled force derivative package. -/
theorem predictionScaledForceDerivInput_of_le
    {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N)
    (j : ℕ) (hj : 1 ≤ j) :
    Nonempty (PredictionScaledForceDerivInput α χ row N lval j) := by
  have _ := hj
  refine ⟨{
    C := scaledForceDerivConstant hα hχ row hrow hd hdα hN hl hlh
    C_nonneg := fun k =>
      scaledForceDerivConstant_nonneg hα hχ row hrow hd hdα hN hl hlh k
    deriv := fun k hk1 hkj p =>
      scaledForceDerivConstant_bound hα hχ row hrow hd hdα hN hl hlh k hk1 p }⟩

/-- The order-two specialization of the scaled derivative input. -/
theorem predictionScaledForceDerivInput_two
    {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N) :
    Nonempty (PredictionScaledForceDerivInput α χ row N lval 2) :=
  predictionScaledForceDerivInput_of_le hα hχ row hrow hd hdα hN hl hlh 2
    (by norm_num)

end RieszChaos
