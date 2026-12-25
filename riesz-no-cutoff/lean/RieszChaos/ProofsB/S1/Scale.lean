module

public import RieszChaos.Estimates.SignDefsPart1

/-!
# Scale estimates for the prediction force `Q_l` (job S1)

Properties of `θ_l`, `ρ_l`, `B_l` from TeX 1291-1295 and `eq:curl`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace Matrix BigOperators

namespace RieszChaos

lemma predictionP_pos_s1 {row : ScalesRow} (hd : (row.d : ℝ) < 1) :
    0 < predictionP row := by
  unfold predictionP
  exact one_div_pos.mpr (by linarith)

lemma predictionRho_sq (row : ScalesRow) (N : ℕ) (lval : ℝ) (W : Pos) :
    predictionRho row N lval W ^ 2 =
      (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) / (1 + ‖W‖ ^ 2) := by
  unfold predictionRho
  exact Real.sq_sqrt (by positivity)

lemma predictionTheta_le_one_s1 {row : ScalesRow} (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N) :
    predictionTheta row N lval ≤ 1 := by
  unfold predictionTheta signH
  have hh : 0 < lengthScale row.h N := lengthScale_pos row.h hN
  have hratio : 0 ≤ lval / lengthScale row.h N := div_nonneg hl.le hh.le
  have hratio1 : lval / lengthScale row.h N ≤ 1 := (div_le_one hh).mpr hlh
  have hp : 0 < predictionP row := predictionP_pos_s1 hd
  have hexp : 0 < 1 / (1 + predictionP row) := by positivity
  exact Real.rpow_le_one hratio hratio1 hexp.le

lemma predictionRho_le_one {row : ScalesRow} (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N) (W : Pos) :
    predictionRho row N lval W ≤ 1 := by
  have hθ := predictionTheta_le_one_s1 hd hN hl hlh
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  rw [predictionRho]
  apply Real.sqrt_le_one.mpr
  have hden : 0 < 1 + ‖W‖ ^ 2 := by positivity
  rw [div_le_one hden]
  have hW : 0 ≤ ‖W‖ ^ 2 * (1 - predictionTheta row N lval ^ 2) :=
    mul_nonneg (sq_nonneg _) (by nlinarith)
  nlinarith [sq_nonneg ‖W‖, sq_nonneg (predictionTheta row N lval), hθ, hθpos]

lemma predictionTheta_le_rho {row : ScalesRow} (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N) (W : Pos) :
    predictionTheta row N lval ≤ predictionRho row N lval W := by
  have hθ := predictionTheta_le_one_s1 hd hN hl hlh
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hρpos : 0 < predictionRho row N lval W :=
    predictionRho_pos row N lval W hθpos
  rw [← Real.sqrt_sq (le_of_lt hθpos), ← Real.sqrt_sq (le_of_lt hρpos)]
  rw [Real.sqrt_le_sqrt_iff (by positivity)]
  rw [predictionRho_sq]
  have hden : 0 < 1 + ‖W‖ ^ 2 := by positivity
  rw [le_div_iff₀ hden]
  have hW : 0 ≤ ‖W‖ ^ 2 * (1 - predictionTheta row N lval ^ 2) :=
    mul_nonneg (sq_nonneg _) (by nlinarith)
  nlinarith [sq_nonneg ‖W‖, sq_nonneg (predictionTheta row N lval), hθ]

lemma predictionRadius_div_predictionRho_le {row : ScalesRow}
    (hd : (row.d : ℝ) < 1) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N) (W : Pos) :
    predictionRadius row N lval W / predictionRho row N lval W ≤ signH row N := by
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hρpos : 0 < predictionRho row N lval W :=
    predictionRho_pos row N lval W hθpos
  have hθ := predictionTheta_le_rho hd hN hl hlh W
  have hratio : predictionRadius row N lval W / predictionRho row N lval W =
      lval * predictionRho row N lval W ^ (-(predictionP row) - 1) := by
    unfold predictionRadius
    rw [div_eq_mul_inv, ← Real.rpow_neg_one (predictionRho row N lval W)]
    have hpowadd : predictionRho row N lval W ^ (-(predictionP row)) *
        predictionRho row N lval W ^ (-1 : ℝ) =
        predictionRho row N lval W ^ (-(predictionP row) - 1) := by
      rw [← Real.rpow_add hρpos]
      congr 1
    rw [mul_assoc, hpowadd]
  have hexpneg : -(predictionP row) - 1 < 0 := by
    have hp := predictionP_pos_s1 hd; linarith
  have hpow : predictionRho row N lval W ^ (-(predictionP row) - 1) ≤
      predictionTheta row N lval ^ (-(predictionP row) - 1) :=
    Real.rpow_le_rpow_of_nonpos hθpos hθ hexpneg.le
  calc predictionRadius row N lval W / predictionRho row N lval W
      = lval * predictionRho row N lval W ^ (-(predictionP row) - 1) := hratio
    _ ≤ lval * predictionTheta row N lval ^ (-(predictionP row) - 1) := by
        gcongr
    _ = signH row N := by
        unfold predictionTheta signH
        have hh : 0 < lengthScale row.h N := lengthScale_pos row.h hN
        have hlh' : 0 < lval / lengthScale row.h N := div_pos hl hh
        have hp1 : 0 < 1 + predictionP row := by linarith [predictionP_pos_s1 hd]
        have hexp2 : (1 / (1 + predictionP row)) * (-(predictionP row) - 1) = -1 := by
          field_simp [hp1.ne']
          ring
        rw [← Real.rpow_mul hlh'.le, hexp2, Real.rpow_neg_one]
        field_simp [hl.ne', hh.ne']

lemma predictionRadius_le_signH {row : ScalesRow} (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N) (W : Pos) :
    predictionRadius row N lval W ≤ signH row N := by
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hρpos : 0 < predictionRho row N lval W :=
    predictionRho_pos row N lval W hθpos
  have h1 := predictionRadius_div_predictionRho_le hd hN hl hlh W
  have h2 := predictionRho_le_one hd hN hl hlh W
  have h3 : predictionRadius row N lval W / predictionRho row N lval W *
      predictionRho row N lval W = predictionRadius row N lval W :=
    div_mul_cancel₀ _ hρpos.ne'
  nlinarith [predictionRadius_pos row hN hl W]

end RieszChaos
