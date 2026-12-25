module

public import RieszChaos.ProofsB.S4.S4Defs
public import RieszChaos.ProofsB.S4.S4GoodDefs
public import RieszChaos.ProofsB.S4.S4Faa
public import RieszChaos.ProofsB.S4.S4Integral
public import RieszChaos.ProofsB.S1.Results

/-!
# Auxiliary bounds for the `eq:links` proof

Scale lower bounds for `B_l = predictionRadius`, the global majorant bound
`M^l ≤ 1 + max 1 (l^{-(3-d)})`, and the corresponding global bound for the
scaled force `Q̃` (from the proved S1 plan bound).  These turn the pointwise
`eq:links` estimate into an integrable bound over `r ∈ [0,h]`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff

namespace RieszChaos

lemma signH_pos' (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) : 0 < signH row N :=
  lengthScale_pos row.h hN

lemma signB_pos' (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) : 0 < signB row N := by
  unfold signB lengthScale
  exact Real.rpow_pos_of_pos (by exact_mod_cast hN) _

lemma signBPrime_pos' (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) : 0 < signBPrime row N := by
  unfold signBPrime lengthScale
  exact Real.rpow_pos_of_pos (by exact_mod_cast hN) _

lemma lengthScale_le_one' (p : ℝ) (hp : 0 ≤ p) {N : ℕ} (hN : 1 ≤ N) :
    lengthScale p N ≤ 1 := by
  unfold lengthScale
  have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact Real.rpow_le_one_of_one_le_of_nonpos hN' (by linarith)

lemma signH_le_one' (row : ScalesRow) (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N) :
    signH row N ≤ 1 := by
  unfold signH
  refine lengthScale_le_one' (row.h : ℝ) ?_ hN
  rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]

lemma predictionRadius_ge_lval (row : ScalesRow) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N) (W : Pos) :
    lval ≤ predictionRadius row N lval W := by
  unfold predictionRadius
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hρpos : 0 < predictionRho row N lval W := predictionRho_pos row N lval W hθpos
  have hρle : predictionRho row N lval W ≤ 1 := predictionRho_le_one hd hN hl hlh W
  have hp : 0 < predictionP row := predictionP_pos_s1 hd
  have hpow : 1 ≤ predictionRho row N lval W ^ (-predictionP row) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρpos hρle (by linarith)
  calc lval = lval * 1 := (mul_one _).symm
    _ ≤ lval * predictionRho row N lval W ^ (-predictionP row) :=
        mul_le_mul_of_nonneg_left hpow hl.le

lemma predictionM_ge_one (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ}
    (hl : 0 < lval) (Y W : Pos) :
    1 ≤ predictionM row N lval Y W := by
  unfold predictionM
  have hbase : 0 < predictionRadius row N lval W + ‖Y‖ :=
    add_pos_of_pos_of_nonneg (predictionRadius_pos row hN hl W) (norm_nonneg Y)
  have hnn : 0 ≤ (predictionRadius row N lval W + ‖Y‖) ^ (-3 + (row.d : ℝ)) :=
    Real.rpow_nonneg hbase.le _
  linarith

lemma predictionM_le_Mbar (row : ScalesRow) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N) (Y W : Pos) :
    predictionM row N lval Y W ≤ 1 + max 1 (lval ^ (-(3 - (row.d : ℝ)))) := by
  unfold predictionM
  have hexp_eq : (-3 + (row.d : ℝ)) = -(3 - (row.d : ℝ)) := by ring
  rw [hexp_eq]
  have hB : lval ≤ predictionRadius row N lval W :=
    predictionRadius_ge_lval row hd hN hl hlh W
  have hbase : 0 < predictionRadius row N lval W + ‖Y‖ :=
    add_pos_of_pos_of_nonneg (predictionRadius_pos row hN hl W) (norm_nonneg Y)
  have hbase_ge : lval ≤ predictionRadius row N lval W + ‖Y‖ := by
    have := norm_nonneg Y; linarith
  have hexp : -(3 - (row.d : ℝ)) ≤ 0 := by linarith
  have hbound : (predictionRadius row N lval W + ‖Y‖) ^ (-(3 - (row.d : ℝ))) ≤
      max 1 (lval ^ (-(3 - (row.d : ℝ)))) := by
    rcases le_or_gt 1 (predictionRadius row N lval W + ‖Y‖) with h1 | h1
    · have hle := Real.rpow_le_one_of_one_le_of_nonpos h1 hexp
      exact hle.trans (le_max_left _ _)
    · have hle := Real.rpow_le_rpow_of_nonpos hl hbase_ge hexp
      exact hle.trans (le_max_right _ _)
  linarith

lemma predictionMScaled_le_Mbar (row : ScalesRow) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N) (b h : ℝ) (p : Phase) :
    predictionMScaled row N lval b h p ≤ 1 + max 1 (lval ^ (-(3 - (row.d : ℝ)))) :=
  predictionM_le_Mbar row hd hN hl hlh _ _

/-- Global bound for the scaled regularised force `Q̃` at fixed `l`, using the
proved S1 plan bound `predictionQ_norm_le_plan`. -/
lemma scaledPredictionQ_norm_le_global
    {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N)
    {b h : ℝ} (hb : 0 < b) (hh : 0 < h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : Phase,
      ‖scaledPredictionQ α χ row N lval b h p‖ ≤ C := by
  obtain ⟨C0, hC0, hC⟩ := predictionQ_norm_le_plan hα hχ row hd hN hl hlh
  have hexp : -(1 + α) ≤ 0 := by linarith [hα.pos]
  have hQbound : ∀ Y W : Pos,
      ‖predictionQ α χ row N lval Y W‖ ≤ C0 * (1 + max 1 (lval ^ (-(1 + α)))) := by
    intro Y W
    have hB := predictionRadius_ge_lval row hd hN hl hlh W
    have hbase : 0 < predictionRadius row N lval W + ‖Y‖ :=
      add_pos_of_pos_of_nonneg (predictionRadius_pos row hN hl W) (norm_nonneg Y)
    have hbase_ge : lval ≤ predictionRadius row N lval W + ‖Y‖ := by
      have := norm_nonneg Y; linarith
    have hcorr : (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) ≤
        max 1 (lval ^ (-(1 + α))) := by
      rcases le_or_gt 1 (predictionRadius row N lval W + ‖Y‖) with h1 | h1
      · exact (Real.rpow_le_one_of_one_le_of_nonpos h1 hexp).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow_of_nonpos hl hbase_ge hexp).trans (le_max_right _ _)
    have h1 := hC Y W
    have h2 : 1 + (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) ≤
        1 + max 1 (lval ^ (-(1 + α))) := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hC0)
  refine ⟨(h / b) * C0 * (1 + max 1 (lval ^ (-(1 + α)))), by positivity, ?_⟩
  intro p
  unfold scaledPredictionQ
  rw [norm_smul]
  have hratio : ‖(h / b : ℝ)‖ = h / b := abs_of_pos (div_pos hh hb)
  rw [hratio]
  calc (h / b) * ‖predictionQ α χ row N lval (b • p.1) (((b / h : ℝ)) • p.2)‖
      ≤ (h / b) * (C0 * (1 + max 1 (lval ^ (-(1 + α))))) := by
        gcongr
        exact hQbound _ _
    _ = (h / b) * C0 * (1 + max 1 (lval ^ (-(1 + α)))) := by ring

end RieszChaos
