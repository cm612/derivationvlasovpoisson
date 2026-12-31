module

public import RieszChaos.ProofsB.S5.S5Majorant

/-! # A sharper majorant comparison for the strict good set -/

@[expose] public section

namespace RieszChaos.ProofsB

theorem sge_MScaled_le_close
    (row : ScalesRow) (hd : (row.d : ℝ) < 1) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N)
    {p q : Phase} {ε : ℝ}
    (hclose : ‖p - q‖ ≤ ε)
    (hε : signBPrime row N * ε * (predictionP row + 1) ≤ lval / 9) :
    predictionMScaled row N lval (signBPrime row N) (signH row N) p ≤
      (3 / 2) * predictionMScaled row N lval (signBPrime row N) (signH row N) q := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hhpos : 0 < h := signH_pos'' row hN
  have hp_pos : 0 < predictionP row := predictionP_pos_s1 hd
  have hd0 : 0 ≤ (row.d : ℝ) := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  let Yp : Pos := b • p.1
  let Wp : Pos := (b / h : ℝ) • p.2
  let Yq : Pos := b • q.1
  let Wq : Pos := (b / h : ℝ) • q.2
  have hfst : ‖p.1 - q.1‖ ≤ ‖p - q‖ := by
    have hle := le_max_left ‖(p - q).1‖ ‖(p - q).2‖
    rw [← Prod.norm_def] at hle
    simpa using hle
  have hsnd : ‖p.2 - q.2‖ ≤ ‖p - q‖ := by
    have hle := le_max_right ‖(p - q).1‖ ‖(p - q).2‖
    rw [← Prod.norm_def] at hle
    simpa using hle
  have hYdiff : ‖Yp - Yq‖ ≤ b * ε := by
    have hEq : Yp - Yq = b • (p.1 - q.1) := by
      simp [Yp, Yq, smul_sub]
    rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_pos hbpos]
    exact mul_le_mul_of_nonneg_left (hfst.trans hclose) hbpos.le
  have hWdiff : ‖Wp - Wq‖ ≤ (b / h) * ε := by
    have hEq : Wp - Wq = (b / h : ℝ) • (p.2 - q.2) := by
      simp [Wp, Wq, smul_sub]
    rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hbpos hhpos)]
    exact mul_le_mul_of_nonneg_left (hsnd.trans hclose) (div_nonneg hbpos.le hhpos.le)
  have hBdiff : ‖predictionRadius row N lval Wp - predictionRadius row N lval Wq‖ ≤
      predictionP row * b * ε := by
    have h1 := predictionRadius_lipschitz_predictionP row hd hN hl hlh Wp Wq
    calc ‖predictionRadius row N lval Wp - predictionRadius row N lval Wq‖
        ≤ predictionP row * h * ‖Wp - Wq‖ := h1
      _ ≤ predictionP row * h * ((b / h) * ε) := by
          gcongr
      _ = predictionP row * b * ε := by
          field_simp [hhpos.ne']
  have hnormdiff : |‖Yp‖ - ‖Yq‖| ≤ ‖Yp - Yq‖ := abs_norm_sub_norm_le Yp Yq
  have hbase_diff : |(predictionRadius row N lval Wp + ‖Yp‖) -
      (predictionRadius row N lval Wq + ‖Yq‖)| ≤ b * ε * (predictionP row + 1) := by
    calc |(predictionRadius row N lval Wp + ‖Yp‖) -
          (predictionRadius row N lval Wq + ‖Yq‖)|
        = |(predictionRadius row N lval Wp - predictionRadius row N lval Wq) +
            (‖Yp‖ - ‖Yq‖)| := by congr 1; ring
      _ ≤ |predictionRadius row N lval Wp - predictionRadius row N lval Wq| +
            |‖Yp‖ - ‖Yq‖| := abs_add_le _ _
      _ ≤ predictionP row * b * ε + b * ε := by
          refine add_le_add ?_ (hnormdiff.trans hYdiff)
          rw [Real.norm_eq_abs] at hBdiff
          exact hBdiff
      _ = b * ε * (predictionP row + 1) := by ring
  let A := predictionRadius row N lval Wp + ‖Yp‖
  let B := predictionRadius row N lval Wq + ‖Yq‖
  have hAB : |A - B| ≤ lval / 9 := hbase_diff.trans hε
  have hB : lval ≤ B := (predictionRadius_ge_lval row hd hN hl hlh Wq).trans
    (le_add_of_nonneg_right (norm_nonneg Yq))
  have hBp : 0 < B := hl.trans_le hB
  have hA : B / (9 / 8 : ℝ) ≤ A := by
    have hLow := (abs_le.mp hAB).1
    linarith
  let ν := -3 + (row.d : ℝ)
  have hν : ν ≤ 0 := by dsimp [ν]; linarith
  have hν' : -ν ≤ 3 := by dsimp [ν]; linarith
  have hpow : A ^ ν ≤ (3 / 2) * B ^ ν := by
    calc
      _ ≤ (B / (9 / 8 : ℝ)) ^ ν := Real.rpow_le_rpow_of_nonpos (by positivity) hA hν
      _ = B ^ ν * (9 / 8 : ℝ) ^ (-ν) := by
        rw [Real.div_rpow hBp.le (by norm_num : (0:ℝ) ≤ 9/8),
          div_eq_mul_inv, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 9/8)]
      _ ≤ B ^ ν * (9 / 8 : ℝ) ^ (3 : ℝ) := by
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hν')
          (Real.rpow_nonneg hBp.le _)
      _ ≤ _ := by
        rw [mul_comm (3/2:ℝ)]
        exact mul_le_mul_of_nonneg_left (by norm_num [Real.rpow_natCast]) (Real.rpow_nonneg hBp.le _)
  change 1 + A ^ ν ≤ (3 / 2 : ℝ) * (1 + B ^ ν)
  linarith

#print axioms sge_MScaled_le_close

end RieszChaos.ProofsB
