module

public import RieszChaos.ProofsB.S1.RadiusGradCore

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace Matrix BigOperators

namespace RieszChaos
/-- The vector gradient of `B_l(W)`: `∇_W B_l(W) = 2 g'(|W|²) W`. -/
noncomputable def predictionGradRadius (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (W : Pos) : Pos :=
  (2 * predScalarDeriv row N lval (‖W‖ ^ 2)) • W

lemma predictionRadius_fderiv_eq_inner (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : 0 < lval) (W v : Pos) :
    fderiv ℝ (predictionRadius row N lval) W v =
      ⟪predictionGradRadius row N lval W, v⟫_ℝ := by
  rw [predictionRadius_fderiv_apply row hN hl W v]
  unfold predictionGradRadius
  rw [real_inner_smul_left]

lemma predictionGradRadius_norm_mul_rho_le (row : ScalesRow) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N) (W : Pos) :
    ‖predictionGradRadius row N lval W‖ * predictionRho row N lval W ≤
      predictionP row * predictionRadius row N lval W := by
  have h := predScalarDeriv_abs_mul_norm_mul_rho_le row hd hN hl hlh W
  unfold predictionGradRadius
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  nlinarith [h]

lemma predictionGradRadius_norm_le (row : ScalesRow) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N) (W : Pos) :
    ‖predictionGradRadius row N lval W‖ ≤
      predictionP row * predictionRadius row N lval W /
        predictionRho row N lval W := by
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hρpos : 0 < predictionRho row N lval W :=
    predictionRho_pos row N lval W hθpos
  have h := predictionGradRadius_norm_mul_rho_le row hd hN hl hlh W
  rw [le_div_iff₀ hρpos]
  simpa [mul_comm] using h

lemma predictionGradRadius_norm_mul_norm_le (row : ScalesRow) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N) (W : Pos) :
    ‖predictionGradRadius row N lval W‖ * ‖W‖ ≤
      predictionP row * predictionRadius row N lval W := by
  have h := predScalarDeriv_abs_mul_norm_sq_le row hd hN hl hlh W
  unfold predictionGradRadius
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  nlinarith [h]

lemma predictionGradRadius_fderiv_apply (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : 0 < lval) (W v : Pos) :
    fderiv ℝ (predictionGradRadius row N lval) W v =
      (2 * predScalarDeriv row N lval (‖W‖ ^ 2)) • v +
        (4 * predScalarDeriv2 row N lval (‖W‖ ^ 2) * ⟪W, v⟫_ℝ) • W := by
  have hs : HasFDerivAt (fun W : Pos => ‖W‖ ^ 2)
      (2 • innerSL ℝ W) W := by
    simpa using (hasStrictFDerivAt_norm_sq W).hasFDerivAt
  have hscalar : HasDerivAt (fun r => 2 * predScalarDeriv row N lval r)
      (2 * predScalarDeriv2 row N lval (‖W‖ ^ 2)) (‖W‖ ^ 2) := by
    have h := hasDerivAt_predScalarDeriv row hN hl (by positivity : 0 ≤ ‖W‖ ^ 2)
    simpa using h.const_mul (2 : ℝ)
  have hc : HasFDerivAt (fun W : Pos => 2 * predScalarDeriv row N lval (‖W‖ ^ 2))
      ((2 * predScalarDeriv2 row N lval (‖W‖ ^ 2)) • (2 • innerSL ℝ W)) W :=
    hscalar.comp_hasFDerivAt (f := fun W : Pos => ‖W‖ ^ 2) (x := W) hs
  have hid : HasFDerivAt (fun W : Pos => W) (ContinuousLinearMap.id ℝ Pos) W :=
    hasFDerivAt_id W
  have hprod := hc.smul hid
  have hfun : predictionGradRadius row N lval =
      (fun W : Pos => 2 * predScalarDeriv row N lval (‖W‖ ^ 2)) • (fun W : Pos => W) := by
    funext W; rfl
  rw [hfun, hprod.fderiv]
  simp [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  congr 1
  ring


/-- Constant for the gradient-derivative bounds (depends only on the row `p = 1/(1-d)`). -/
noncomputable def radiusGradDerivConst (row : ScalesRow) : ℝ :=
  2 * (predictionP row / 2) +
    4 * (predictionP row / 2 * (predictionP row / 2 + 2))

lemma radiusGradDerivConst_nonneg (row : ScalesRow) (hd : (row.d : ℝ) < 1) :
    0 ≤ radiusGradDerivConst row := by
  unfold radiusGradDerivConst
  have := predictionP_pos_s1 hd
  positivity

lemma predictionGradRadius_fderiv_norm_mul_rho_sq_le (row : ScalesRow)
    (hd : (row.d : ℝ) < 1) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N) (W v : Pos) :
    ‖fderiv ℝ (predictionGradRadius row N lval) W v‖ *
        predictionRho row N lval W ^ 2 ≤
      radiusGradDerivConst row * predictionRadius row N lval W * ‖v‖ := by
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hBpos : 0 < predictionRadius row N lval W := predictionRadius_pos row hN hl W
  have hρpos : 0 < predictionRho row N lval W :=
    predictionRho_pos row N lval W hθpos
  have hinner := abs_real_inner_le_norm W v
  have hbound : ‖fderiv ℝ (predictionGradRadius row N lval) W v‖ ≤
      (2 * |predScalarDeriv row N lval (‖W‖ ^ 2)| +
        4 * |predScalarDeriv2 row N lval (‖W‖ ^ 2)| * ‖W‖ ^ 2) * ‖v‖ := by
    rw [predictionGradRadius_fderiv_apply row hN hl W v]
    have hsplit := norm_add_le
      ((2 * predScalarDeriv row N lval (‖W‖ ^ 2)) • v)
      ((4 * predScalarDeriv2 row N lval (‖W‖ ^ 2) * ⟪W, v⟫_ℝ) • W)
    have h1 : ‖(2 * predScalarDeriv row N lval (‖W‖ ^ 2)) • v‖ =
        2 * |predScalarDeriv row N lval (‖W‖ ^ 2)| * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h2 : ‖(4 * predScalarDeriv2 row N lval (‖W‖ ^ 2) * ⟪W, v⟫_ℝ) • W‖ ≤
        4 * |predScalarDeriv2 row N lval (‖W‖ ^ 2)| * ‖W‖ ^ 2 * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hWnn : 0 ≤ ‖W‖ := norm_nonneg W
      have hvnn : 0 ≤ ‖v‖ := norm_nonneg v
      have hin : |⟪W, v⟫_ℝ| ≤ ‖W‖ * ‖v‖ := hinner
      calc 4 * |predScalarDeriv2 row N lval (‖W‖ ^ 2)| * |⟪W, v⟫_ℝ| * ‖W‖
          ≤ 4 * |predScalarDeriv2 row N lval (‖W‖ ^ 2)| * (‖W‖ * ‖v‖) * ‖W‖ := by
            gcongr
        _ = 4 * |predScalarDeriv2 row N lval (‖W‖ ^ 2)| * ‖W‖ ^ 2 * ‖v‖ := by ring
    calc ‖(2 * predScalarDeriv row N lval (‖W‖ ^ 2)) • v +
          (4 * predScalarDeriv2 row N lval (‖W‖ ^ 2) * ⟪W, v⟫_ℝ) • W‖
        ≤ ‖(2 * predScalarDeriv row N lval (‖W‖ ^ 2)) • v‖ +
            ‖(4 * predScalarDeriv2 row N lval (‖W‖ ^ 2) * ⟪W, v⟫_ℝ) • W‖ := hsplit
      _ ≤ 2 * |predScalarDeriv row N lval (‖W‖ ^ 2)| * ‖v‖ +
            4 * |predScalarDeriv2 row N lval (‖W‖ ^ 2)| * ‖W‖ ^ 2 * ‖v‖ := by
          rw [h1]; exact add_le_add (le_refl _) h2
      _ = (2 * |predScalarDeriv row N lval (‖W‖ ^ 2)| +
            4 * |predScalarDeriv2 row N lval (‖W‖ ^ 2)| * ‖W‖ ^ 2) * ‖v‖ := by ring
  have hmul := mul_le_mul_of_nonneg_right hbound (sq_nonneg (predictionRho row N lval W))
  have h1 := predScalarDeriv_abs_mul_rho_sq_le row hd hN hl hlh W
  have h2 := predScalarDeriv2_abs_mul_norm_sq_rho_sq_le row hd hN hl hlh W
  have hvnn : 0 ≤ ‖v‖ := norm_nonneg v
  have h12 : 2 * (|predScalarDeriv row N lval (‖W‖ ^ 2)| *
        predictionRho row N lval W ^ 2) ≤
      2 * ((predictionP row / 2) * predictionRadius row N lval W) := by gcongr
  have h22 : 4 * (|predScalarDeriv2 row N lval (‖W‖ ^ 2)| * ‖W‖ ^ 2 *
        predictionRho row N lval W ^ 2) ≤
      4 * ((predictionP row / 2 * (predictionP row / 2 + 2)) *
        predictionRadius row N lval W) := by gcongr
  calc ‖fderiv ℝ (predictionGradRadius row N lval) W v‖ *
        predictionRho row N lval W ^ 2
      ≤ ((2 * |predScalarDeriv row N lval (‖W‖ ^ 2)| +
          4 * |predScalarDeriv2 row N lval (‖W‖ ^ 2)| * ‖W‖ ^ 2) * ‖v‖) *
          predictionRho row N lval W ^ 2 := hmul
    _ = 2 * (|predScalarDeriv row N lval (‖W‖ ^ 2)| *
          predictionRho row N lval W ^ 2) * ‖v‖ +
        4 * (|predScalarDeriv2 row N lval (‖W‖ ^ 2)| * ‖W‖ ^ 2 *
          predictionRho row N lval W ^ 2) * ‖v‖ := by ring
    _ ≤ 2 * ((predictionP row / 2) * predictionRadius row N lval W) * ‖v‖ +
        4 * ((predictionP row / 2 * (predictionP row / 2 + 2)) *
          predictionRadius row N lval W) * ‖v‖ := by
        nlinarith [mul_le_mul_of_nonneg_right h12 hvnn,
          mul_le_mul_of_nonneg_right h22 hvnn]
    _ = radiusGradDerivConst row * predictionRadius row N lval W * ‖v‖ := by
        unfold radiusGradDerivConst
        ring

lemma predictionGradRadius_fderiv_norm_le (row : ScalesRow)
    (hd : (row.d : ℝ) < 1) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N) (W v : Pos) :
    ‖fderiv ℝ (predictionGradRadius row N lval) W v‖ ≤
      radiusGradDerivConst row * predictionRadius row N lval W /
        predictionRho row N lval W ^ 2 * ‖v‖ := by
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hρpos : 0 < predictionRho row N lval W :=
    predictionRho_pos row N lval W hθpos
  have h := predictionGradRadius_fderiv_norm_mul_rho_sq_le row hd hN hl hlh W v
  have hpos : 0 < predictionRho row N lval W ^ 2 := pow_pos hρpos 2
  have ht : radiusGradDerivConst row * predictionRadius row N lval W /
      predictionRho row N lval W ^ 2 * ‖v‖ =
      (radiusGradDerivConst row * predictionRadius row N lval W * ‖v‖) /
        predictionRho row N lval W ^ 2 := by ring
  rw [ht, le_div_iff₀ hpos]
  simpa [mul_assoc] using h

lemma predictionGradRadius_fderiv_norm_mul_norm_mul_rho_le (row : ScalesRow)
    (hd : (row.d : ℝ) < 1) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N) (W v : Pos) :
    ‖fderiv ℝ (predictionGradRadius row N lval) W v‖ * ‖W‖ *
        predictionRho row N lval W ≤
      radiusGradDerivConst row * predictionRadius row N lval W * ‖v‖ := by
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hBpos : 0 < predictionRadius row N lval W := predictionRadius_pos row hN hl W
  have hρpos : 0 < predictionRho row N lval W :=
    predictionRho_pos row N lval W hθpos
  have hinner := abs_real_inner_le_norm W v
  have hbound : ‖fderiv ℝ (predictionGradRadius row N lval) W v‖ ≤
      (2 * |predScalarDeriv row N lval (‖W‖ ^ 2)| +
        4 * |predScalarDeriv2 row N lval (‖W‖ ^ 2)| * ‖W‖ ^ 2) * ‖v‖ := by
    rw [predictionGradRadius_fderiv_apply row hN hl W v]
    have hsplit := norm_add_le
      ((2 * predScalarDeriv row N lval (‖W‖ ^ 2)) • v)
      ((4 * predScalarDeriv2 row N lval (‖W‖ ^ 2) * ⟪W, v⟫_ℝ) • W)
    have h1 : ‖(2 * predScalarDeriv row N lval (‖W‖ ^ 2)) • v‖ =
        2 * |predScalarDeriv row N lval (‖W‖ ^ 2)| * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h2 : ‖(4 * predScalarDeriv2 row N lval (‖W‖ ^ 2) * ⟪W, v⟫_ℝ) • W‖ ≤
        4 * |predScalarDeriv2 row N lval (‖W‖ ^ 2)| * ‖W‖ ^ 2 * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hWnn : 0 ≤ ‖W‖ := norm_nonneg W
      have hvnn : 0 ≤ ‖v‖ := norm_nonneg v
      calc 4 * |predScalarDeriv2 row N lval (‖W‖ ^ 2)| * |⟪W, v⟫_ℝ| * ‖W‖
          ≤ 4 * |predScalarDeriv2 row N lval (‖W‖ ^ 2)| * (‖W‖ * ‖v‖) * ‖W‖ := by
            gcongr
        _ = 4 * |predScalarDeriv2 row N lval (‖W‖ ^ 2)| * ‖W‖ ^ 2 * ‖v‖ := by ring
    calc ‖(2 * predScalarDeriv row N lval (‖W‖ ^ 2)) • v +
          (4 * predScalarDeriv2 row N lval (‖W‖ ^ 2) * ⟪W, v⟫_ℝ) • W‖
        ≤ ‖(2 * predScalarDeriv row N lval (‖W‖ ^ 2)) • v‖ +
            ‖(4 * predScalarDeriv2 row N lval (‖W‖ ^ 2) * ⟪W, v⟫_ℝ) • W‖ := hsplit
      _ ≤ 2 * |predScalarDeriv row N lval (‖W‖ ^ 2)| * ‖v‖ +
            4 * |predScalarDeriv2 row N lval (‖W‖ ^ 2)| * ‖W‖ ^ 2 * ‖v‖ := by
          rw [h1]; exact add_le_add (le_refl _) h2
      _ = (2 * |predScalarDeriv row N lval (‖W‖ ^ 2)| +
            4 * |predScalarDeriv2 row N lval (‖W‖ ^ 2)| * ‖W‖ ^ 2) * ‖v‖ := by ring
  have hmul := mul_le_mul_of_nonneg_right hbound
    (mul_nonneg (norm_nonneg W) hρpos.le)
  have h1 := predScalarDeriv_abs_mul_norm_mul_rho_le row hd hN hl hlh W
  have h2 := predScalarDeriv2_abs_mul_norm_cube_rho_le row hd hN hl hlh W
  have hvnn : 0 ≤ ‖v‖ := norm_nonneg v
  have h12 : 2 * (|predScalarDeriv row N lval (‖W‖ ^ 2)| * ‖W‖ *
        predictionRho row N lval W) ≤
      2 * ((predictionP row / 2) * predictionRadius row N lval W) := by gcongr
  have h22 : 4 * (|predScalarDeriv2 row N lval (‖W‖ ^ 2)| * ‖W‖ ^ 3 *
        predictionRho row N lval W) ≤
      4 * ((predictionP row / 2 * (predictionP row / 2 + 2)) *
        predictionRadius row N lval W) := by gcongr
  calc ‖fderiv ℝ (predictionGradRadius row N lval) W v‖ * ‖W‖ *
        predictionRho row N lval W
      = ‖fderiv ℝ (predictionGradRadius row N lval) W v‖ *
          (‖W‖ * predictionRho row N lval W) := by ring
    _ ≤ ((2 * |predScalarDeriv row N lval (‖W‖ ^ 2)| +
          4 * |predScalarDeriv2 row N lval (‖W‖ ^ 2)| * ‖W‖ ^ 2) * ‖v‖) *
          (‖W‖ * predictionRho row N lval W) := hmul
    _ = 2 * (|predScalarDeriv row N lval (‖W‖ ^ 2)| * ‖W‖ *
          predictionRho row N lval W) * ‖v‖ +
        4 * (|predScalarDeriv2 row N lval (‖W‖ ^ 2)| * ‖W‖ ^ 3 *
          predictionRho row N lval W) * ‖v‖ := by ring
    _ ≤ 2 * ((predictionP row / 2) * predictionRadius row N lval W) * ‖v‖ +
        4 * ((predictionP row / 2 * (predictionP row / 2 + 2)) *
          predictionRadius row N lval W) * ‖v‖ := by
        nlinarith [mul_le_mul_of_nonneg_right h12 hvnn,
          mul_le_mul_of_nonneg_right h22 hvnn]
    _ = radiusGradDerivConst row * predictionRadius row N lval W * ‖v‖ := by
        unfold radiusGradDerivConst
        ring

lemma predictionGradRadius_fderiv_norm_mul_norm_le (row : ScalesRow)
    (hd : (row.d : ℝ) < 1) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N) (W v : Pos) :
    ‖fderiv ℝ (predictionGradRadius row N lval) W v‖ * ‖W‖ ≤
      radiusGradDerivConst row * predictionRadius row N lval W /
        predictionRho row N lval W * ‖v‖ := by
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hBpos : 0 < predictionRadius row N lval W := predictionRadius_pos row hN hl W
  have hρpos : 0 < predictionRho row N lval W :=
    predictionRho_pos row N lval W hθpos
  have h := predictionGradRadius_fderiv_norm_mul_norm_mul_rho_le row hd hN hl hlh W v
  have ht : radiusGradDerivConst row * predictionRadius row N lval W /
      predictionRho row N lval W * ‖v‖ =
      (radiusGradDerivConst row * predictionRadius row N lval W * ‖v‖) /
        predictionRho row N lval W := by ring
  rw [ht, le_div_iff₀ hρpos]
  simpa [mul_assoc] using h


end RieszChaos
