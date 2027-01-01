module

public import VPFPChaos.Tracking.M7.NumericBasic

/-!
# Block L (m7): explicit numerical choice of the scale `δ`

For `ℓ = N^{-1/3}`, `r = δ ℓ` and `t = ℓ / δ²`, all numerical side conditions of the
single-tag and fraction estimates hold for every `n` once `δ` is smaller than the
explicit positive constant `trkM7_delta0 C₀ κ`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.M7

open CoulombCutoff MeasureTheory Real Set Filter Topology
open scoped NNReal ENNReal
open VPFPChaos.Tracking.X2

/-- **Numerical admissibility.** For `0 < δ ≤ trkM7_delta0 C₀ κ` and every `n`, the
parameters `x = n+2`, `ℓ = x^{-1/3}`, `r = δℓ`, `t = ℓ/δ²` satisfy all the hypotheses of
the single-tag and fraction estimates. -/
theorem trkM7_parameters_good {C₀ κ : ℝ} (hC₀ : 0 < C₀) (hκ : 0 < κ) :
    0 < trkM7_delta0 C₀ κ ∧
    ∀ (n : ℕ) (δ : ℝ), 0 < δ → δ ≤ trkM7_delta0 C₀ κ →
      0 < trkM7_r n δ ∧ trkM7_r n δ ≤ 1 ∧ 0 < trkM7_t n δ ∧
      trkM7_pmax C₀ κ n δ ≤ 1 ∧
      ((3 / 2 : ℝ) * trkM7_x n * trkM7_t n δ + 2 * C₀ ≤ (trkM7_r n δ) ^ (-2 : ℝ)) ∧
      0 < trkM7_x n * trkM7_t n δ / 2 / 3 -
        (n : ℝ) * (trkM7_pmax C₀ κ n δ * C₀ + trkM7_A1 C₀ κ n δ) ∧
      (n : ℝ) * trkM7_pmax C₀ κ n δ +
        3 * (((n : ℝ) * (2 * trkM7_A2 C₀ κ n δ + 2 * C₀ ^ 2)) /
          (trkM7_x n * trkM7_t n δ / 2 / 3 -
            (n : ℝ) * (trkM7_pmax C₀ κ n δ * C₀ + trkM7_A1 C₀ κ n δ)) ^ 2) ≤ 1 / 2 := by
  constructor
  · exact trkM7_delta0_pos hC₀ hκ
  intro n δ hδpos hδle
  -- basic scale facts
  have hx1 : 1 ≤ trkM7_x n := trkM7_x_ge_one n
  have hxpos : 0 < trkM7_x n := trkM7_x_pos n
  have hℓpos : 0 < trkM7_ell n := trkM7_ell_pos n
  have hℓle1 : trkM7_ell n ≤ 1 := trkM7_ell_n_le_one n
  have hxinv_le1 : (trkM7_x n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx1
  have hδ1 : δ ≤ 1 := hδle.trans (trkM7_delta0_le_one hC₀ hκ)
  have hx23 : (trkM7_x n) ^ (2 / 3 : ℝ) = trkM7_x n * trkM7_ell n := trkM7_x_two_thirds n
  have hx23_ge1 : 1 ≤ (trkM7_x n) ^ (2 / 3 : ℝ) :=
    Real.one_le_rpow hx1 (by norm_num)
  have hx43 : (trkM7_x n) ^ (4 / 3 : ℝ) = trkM7_x n * (trkM7_x n) ^ (1 / 3 : ℝ) :=
    trkM7_x_four_thirds n
  have hx13_ge1 : 1 ≤ (trkM7_x n) ^ (1 / 3 : ℝ) := trkM7_one_le_rpow_third hx1
  have hApos : 0 < trkL_spatialConst C₀ κ := trkM7_spatialConst_pos hC₀ hκ
  have hCbpos : 0 < trkM7_Cb C₀ κ := by
    unfold trkM7_Cb; have := Real.pi_pos; positivity
  -- `δ` smallness quantities
  have hKpos : 0 < trkM7_K C₀ κ := trkM7_K_pos hC₀ hκ
  have hKge1 : 1 ≤ trkM7_K C₀ κ := trkM7_K_ge_one hC₀ hκ
  have hδK : δ ≤ 1 / (16 * trkM7_K C₀ κ) := by simpa [trkM7_delta0] using hδle
  have hR1 : 8 * C₀ * δ ^ 2 ≤ 1 := by
    have hKi : 8 * C₀ ≤ trkM7_K C₀ κ := by
      unfold trkM7_K trkM7_Cb
      have hA : 0 < trkL_spatialConst C₀ κ := trkM7_spatialConst_pos hC₀ hκ
      have hp4 : 0 ≤ trkX2_posInt 4 := trkX2_posInt_nonneg 4
      have hrest : 0 ≤ 192 * Real.pi * trkL_spatialConst C₀ κ +
          48 * (trkL_spatialConst C₀ κ * (4 * Real.pi / 3)) * C₀ +
          trkL_spatialConst C₀ κ * (4 * Real.pi / 3) +
          110592 * trkX2_posInt 4 * trkL_spatialConst C₀ κ + 13824 * C₀ ^ 2 + 1 := by
        positivity
      linarith
    have hmono := trkM7_monomial_le (K := trkM7_K C₀ κ) (Ki := 8 * C₀) (δ := δ) (e := 2)
      hKpos (by positivity) hKi hδpos hδ1 hδK (by norm_num)
    nlinarith
  have hR2 : 192 * Real.pi * trkL_spatialConst C₀ κ * δ ^ 3 ≤ 1 := by
    have hKi : 192 * Real.pi * trkL_spatialConst C₀ κ ≤ trkM7_K C₀ κ := by
      unfold trkM7_K trkM7_Cb
      have hA : 0 < trkL_spatialConst C₀ κ := trkM7_spatialConst_pos hC₀ hκ
      have hp4 : 0 ≤ trkX2_posInt 4 := trkX2_posInt_nonneg 4
      have hrest : 0 ≤ 8 * C₀ +
          48 * (trkL_spatialConst C₀ κ * (4 * Real.pi / 3)) * C₀ +
          trkL_spatialConst C₀ κ * (4 * Real.pi / 3) +
          110592 * trkX2_posInt 4 * trkL_spatialConst C₀ κ + 13824 * C₀ ^ 2 + 1 := by
        positivity
      linarith
    have hmono := trkM7_monomial_le (K := trkM7_K C₀ κ)
      (Ki := 192 * Real.pi * trkL_spatialConst C₀ κ) (δ := δ) (e := 3)
      hKpos (by positivity) hKi hδpos hδ1 hδK (by norm_num)
    nlinarith
  have hR3 : 48 * trkM7_Cb C₀ κ * C₀ * δ ^ 5 ≤ 1 := by
    have hKi : 48 * trkM7_Cb C₀ κ * C₀ ≤ trkM7_K C₀ κ := by
      unfold trkM7_K trkM7_Cb
      have hA : 0 < trkL_spatialConst C₀ κ := trkM7_spatialConst_pos hC₀ hκ
      have hp4 : 0 ≤ trkX2_posInt 4 := trkX2_posInt_nonneg 4
      have hrest : 0 ≤ 8 * C₀ + 192 * Real.pi * trkL_spatialConst C₀ κ +
          trkL_spatialConst C₀ κ * (4 * Real.pi / 3) +
          110592 * trkX2_posInt 4 * trkL_spatialConst C₀ κ + 13824 * C₀ ^ 2 + 1 := by
        positivity
      linarith
    have hmono := trkM7_monomial_le (K := trkM7_K C₀ κ)
      (Ki := 48 * trkM7_Cb C₀ κ * C₀) (δ := δ) (e := 5)
      hKpos (by positivity) hKi hδpos hδ1 hδK (by norm_num)
    nlinarith
  have hR4 : trkM7_Cb C₀ κ * δ ^ 3 ≤ 1 / 16 := by
    have hKi : trkM7_Cb C₀ κ ≤ trkM7_K C₀ κ := by
      unfold trkM7_K trkM7_Cb
      have hA : 0 < trkL_spatialConst C₀ κ := trkM7_spatialConst_pos hC₀ hκ
      have hp4 : 0 ≤ trkX2_posInt 4 := trkX2_posInt_nonneg 4
      have hrest : 0 ≤ 8 * C₀ + 192 * Real.pi * trkL_spatialConst C₀ κ +
          48 * (trkL_spatialConst C₀ κ * (4 * Real.pi / 3)) * C₀ +
          110592 * trkX2_posInt 4 * trkL_spatialConst C₀ κ + 13824 * C₀ ^ 2 + 1 := by
        positivity
      linarith
    exact trkM7_monomial_le (K := trkM7_K C₀ κ) (Ki := trkM7_Cb C₀ κ) (δ := δ) (e := 3)
      hKpos (by unfold trkM7_Cb; have := trkM7_spatialConst_pos hC₀ hκ; positivity)
      hKi hδpos hδ1 hδK (by norm_num)
  -- radius and threshold
  have hrpos : 0 < trkM7_r n δ := by
    unfold trkM7_r; exact mul_pos hδpos hℓpos
  have hrle1 : trkM7_r n δ ≤ 1 := by
    unfold trkM7_r
    calc δ * trkM7_ell n ≤ 1 * 1 := mul_le_mul hδ1 hℓle1 hℓpos.le zero_le_one
      _ = 1 := one_mul 1
  have htpos : 0 < trkM7_t n δ := by
    unfold trkM7_t; positivity
  have hr3 : (trkM7_r n δ) ^ 3 = δ ^ 3 * (trkM7_x n)⁻¹ := by
    unfold trkM7_r
    rw [mul_pow, trkM7_ell_cube n]
  -- pmax bound
  have hpmax1 : trkM7_pmax C₀ κ n δ ≤ 1 := by
    unfold trkM7_pmax
    rw [hr3]
    have h1 : δ ^ 3 * (trkM7_x n)⁻¹ ≤ δ ^ 3 := by
      calc δ ^ 3 * (trkM7_x n)⁻¹ ≤ δ ^ 3 * 1 :=
            mul_le_mul_of_nonneg_left hxinv_le1 (by positivity)
        _ = δ ^ 3 := mul_one _
    have h2 : δ ^ 3 ≤ 1 := by nlinarith [pow_pos hδpos 3, pow_le_one₀ (n := 3) hδpos.le hδ1]
    have h3 : trkL_spatialConst C₀ κ * (4 * Real.pi / 3) * (δ ^ 3 * (trkM7_x n)⁻¹) ≤
        trkM7_Cb C₀ κ * δ ^ 3 := by
      unfold trkM7_Cb
      have hnn : 0 ≤ trkL_spatialConst C₀ κ * (4 * Real.pi / 3) := by positivity
      calc trkL_spatialConst C₀ κ * (4 * Real.pi / 3) * (δ ^ 3 * (trkM7_x n)⁻¹)
          ≤ trkL_spatialConst C₀ κ * (4 * Real.pi / 3) * δ ^ 3 :=
            mul_le_mul_of_nonneg_left h1 hnn
      _ = (trkL_spatialConst C₀ κ * (4 * Real.pi / 3)) * δ ^ 3 := by ring
    have h4 : trkM7_Cb C₀ κ * δ ^ 3 ≤ 1 / 16 := hR4
    linarith
  -- rpow identities
  have hℓneg : (trkM7_ell n) ^ (-2 : ℝ) = (trkM7_x n) ^ (2 / 3 : ℝ) :=
    trkM7_ell_rpow_neg_two hxpos
  have hr_neg2 : (trkM7_r n δ) ^ (-2 : ℝ) = (trkM7_x n) ^ (2 / 3 : ℝ) / δ ^ 2 := by
    unfold trkM7_r
    have hmul : (δ * trkM7_ell n) ^ (-2 : ℝ) =
        δ ^ (-2 : ℝ) * (trkM7_ell n) ^ (-2 : ℝ) :=
      Real.mul_rpow hδpos.le hℓpos.le
    rw [hmul, hℓneg]
    rw [show δ ^ (-2 : ℝ) = (δ ^ 2)⁻¹ by
      rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hδpos.le,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
    field_simp
  have hxt : trkM7_x n * trkM7_t n δ = (trkM7_x n) ^ (2 / 3 : ℝ) / (2 * δ ^ 2) := by
    unfold trkM7_t
    rw [show trkM7_x n * (trkM7_ell n / (2 * δ ^ 2)) =
        (trkM7_x n * trkM7_ell n) / (2 * δ ^ 2) by ring]
    rw [← hx23]
  -- (hnum)
  have hnum : (3 / 2 : ℝ) * trkM7_x n * trkM7_t n δ + 2 * C₀ ≤ (trkM7_r n δ) ^ (-2 : ℝ) := by
    rw [hr_neg2, show (3 / 2 : ℝ) * trkM7_x n * trkM7_t n δ =
         (3 / 2 : ℝ) * (trkM7_x n * trkM7_t n δ) by ring, hxt]
    have hkey : 8 * C₀ * δ ^ 2 ≤ (trkM7_x n) ^ (2 / 3 : ℝ) := le_trans hR1 hx23_ge1
    have hkey2 : 2 * C₀ ≤ (trkM7_x n) ^ (2 / 3 : ℝ) / (4 * δ ^ 2) := by
      rw [le_div_iff₀ (by positivity : 0 < 4 * δ ^ 2)]
      nlinarith
    have hhalf : (1 / 4 : ℝ) * ((trkM7_x n) ^ (2 / 3 : ℝ) / δ ^ 2) =
        (trkM7_x n) ^ (2 / 3 : ℝ) / (4 * δ ^ 2) := by field_simp
    have hX : 2 * C₀ ≤ (1 / 4 : ℝ) * ((trkM7_x n) ^ (2 / 3 : ℝ) / δ ^ 2) := by
      rw [hhalf]; exact hkey2
    rw [show (3 / 2 : ℝ) * ((trkM7_x n) ^ (2 / 3 : ℝ) / (2 * δ ^ 2)) + 2 * C₀ =
        (3 / 4 : ℝ) * ((trkM7_x n) ^ (2 / 3 : ℝ) / δ ^ 2) + 2 * C₀ by ring]
    linarith [hX]
  -- denominator bound
  have hn_le_x : (n : ℝ) ≤ trkM7_x n := by
    unfold trkM7_x; norm_num
  have hnxinv_le1 : (n : ℝ) * (trkM7_x n)⁻¹ ≤ 1 := by
    have h : (n : ℝ) / trkM7_x n ≤ 1 := by
      rw [div_le_one hxpos]; exact hn_le_x
    simpa [div_eq_mul_inv] using h
  have hden_upper : (n : ℝ) * (trkM7_pmax C₀ κ n δ * C₀ + trkM7_A1 C₀ κ n δ) ≤
      (trkM7_x n) ^ (2 / 3 : ℝ) / (16 * δ ^ 2) := by
    -- first piece: the ball term
    have hterm1 : (n : ℝ) * (trkM7_pmax C₀ κ n δ * C₀) ≤ trkM7_Cb C₀ κ * C₀ * δ ^ 3 := by
      unfold trkM7_pmax
      rw [hr3]
      calc (n : ℝ) * (trkL_spatialConst C₀ κ * (4 * Real.pi / 3) *
            (δ ^ 3 * (trkM7_x n)⁻¹) * C₀)
          = (trkL_spatialConst C₀ κ * (4 * Real.pi / 3) * C₀ * δ ^ 3) *
              ((n : ℝ) * (trkM7_x n)⁻¹) := by ring
        _ ≤ (trkL_spatialConst C₀ κ * (4 * Real.pi / 3) * C₀ * δ ^ 3) * 1 :=
            mul_le_mul_of_nonneg_left hnxinv_le1 (by positivity)
        _ = trkM7_Cb C₀ κ * C₀ * δ ^ 3 := by unfold trkM7_Cb; ring
    -- second piece: the sphere term
    have hterm2 : (n : ℝ) * trkM7_A1 C₀ κ n δ ≤
        8 * Real.pi * trkL_spatialConst C₀ κ * δ * (trkM7_x n) ^ (2 / 3 : ℝ) := by
      unfold trkM7_A1 trkM7_r
      have h1 : (n : ℝ) * (δ * trkM7_ell n) ≤ trkM7_x n * (δ * trkM7_ell n) :=
        mul_le_mul_of_nonneg_right hn_le_x (by positivity)
      have hcoef : 0 ≤ 8 * Real.pi * trkL_spatialConst C₀ κ := by
        have := Real.pi_pos; positivity
      calc (n : ℝ) * (trkL_spatialConst C₀ κ * (8 * Real.pi * (δ * trkM7_ell n)))
          = (8 * Real.pi * trkL_spatialConst C₀ κ) * ((n : ℝ) * (δ * trkM7_ell n)) := by ring
        _ ≤ (8 * Real.pi * trkL_spatialConst C₀ κ) *
              (trkM7_x n * (δ * trkM7_ell n)) := mul_le_mul_of_nonneg_left h1 hcoef
        _ = 8 * Real.pi * trkL_spatialConst C₀ κ * δ * (trkM7_x n * trkM7_ell n) := by ring
        _ = 8 * Real.pi * trkL_spatialConst C₀ κ * δ * (trkM7_x n) ^ (2 / 3 : ℝ) := by
            rw [← hx23]
    -- coefficient bound
    have hcoef_le : 8 * Real.pi * trkL_spatialConst C₀ κ * δ ≤ 1 / (24 * δ ^ 2) := by
      rw [le_div_iff₀ (by positivity : 0 < 24 * δ ^ 2)]
      have : 8 * Real.pi * trkL_spatialConst C₀ κ * δ * (24 * δ ^ 2) =
          192 * Real.pi * trkL_spatialConst C₀ κ * δ ^ 3 := by ring
      rw [this]
      exact hR2
    have hpieceA : 8 * Real.pi * trkL_spatialConst C₀ κ * δ * (trkM7_x n) ^ (2 / 3 : ℝ)
        ≤ (trkM7_x n) ^ (2 / 3 : ℝ) / (24 * δ ^ 2) := by
      have hx23nonneg : 0 ≤ (trkM7_x n) ^ (2 / 3 : ℝ) :=
        le_of_lt (Real.rpow_pos_of_pos hxpos _)
      calc 8 * Real.pi * trkL_spatialConst C₀ κ * δ * (trkM7_x n) ^ (2 / 3 : ℝ)
          ≤ (1 / (24 * δ ^ 2)) * (trkM7_x n) ^ (2 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_right hcoef_le hx23nonneg
        _ = (trkM7_x n) ^ (2 / 3 : ℝ) / (24 * δ ^ 2) := by ring
    have hcb_le : trkM7_Cb C₀ κ * C₀ * δ ^ 3 ≤ 1 / (48 * δ ^ 2) := by
      rw [le_div_iff₀ (by positivity : 0 < 48 * δ ^ 2)]
      have : trkM7_Cb C₀ κ * C₀ * δ ^ 3 * (48 * δ ^ 2) =
          48 * trkM7_Cb C₀ κ * C₀ * δ ^ 5 := by ring
      rw [this]
      exact hR3
    have hpieceB : trkM7_Cb C₀ κ * C₀ * δ ^ 3 ≤
        (trkM7_x n) ^ (2 / 3 : ℝ) / (48 * δ ^ 2) := by
      refine hcb_le.trans ?_
      rw [div_le_div_iff₀ (by positivity : 0 < 48 * δ ^ 2)
        (by positivity : 0 < 48 * δ ^ 2)]
      nlinarith [hx23_ge1]
    calc (n : ℝ) * (trkM7_pmax C₀ κ n δ * C₀ + trkM7_A1 C₀ κ n δ)
        = (n : ℝ) * (trkM7_pmax C₀ κ n δ * C₀) + (n : ℝ) * trkM7_A1 C₀ κ n δ := by ring
      _ ≤ trkM7_Cb C₀ κ * C₀ * δ ^ 3 +
            8 * Real.pi * trkL_spatialConst C₀ κ * δ * (trkM7_x n) ^ (2 / 3 : ℝ) :=
          add_le_add hterm1 hterm2
      _ ≤ (trkM7_x n) ^ (2 / 3 : ℝ) / (48 * δ ^ 2) +
            (trkM7_x n) ^ (2 / 3 : ℝ) / (24 * δ ^ 2) := add_le_add hpieceB hpieceA
      _ = (trkM7_x n) ^ (2 / 3 : ℝ) / (16 * δ ^ 2) := by ring
  -- gap
  have hx23pos : 0 < (trkM7_x n) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hxpos _
  have hden_lt : (trkM7_x n) ^ (2 / 3 : ℝ) / (16 * δ ^ 2) <
      (trkM7_x n) ^ (2 / 3 : ℝ) / (12 * δ ^ 2) := by
    rw [div_lt_div_iff₀ (by positivity : 0 < 16 * δ ^ 2) (by positivity : 0 < 12 * δ ^ 2)]
    nlinarith [hx23pos]
  have hxt6 : trkM7_x n * trkM7_t n δ / 2 / 3 =
      (trkM7_x n) ^ (2 / 3 : ℝ) / (12 * δ ^ 2) := by
    rw [hxt]; ring
  have hgap : 0 < trkM7_x n * trkM7_t n δ / 2 / 3 -
      (n : ℝ) * (trkM7_pmax C₀ κ n δ * C₀ + trkM7_A1 C₀ κ n δ) := by
    rw [hxt6]
    linarith
  -- smallness of the Chebyshev fraction
  have hthr_ge : (trkM7_x n) ^ (2 / 3 : ℝ) / (48 * δ ^ 2) ≤
      trkM7_x n * trkM7_t n δ / 2 / 3 -
        (n : ℝ) * (trkM7_pmax C₀ κ n δ * C₀ + trkM7_A1 C₀ κ n δ) := by
    rw [hxt6]
    have hdiff : (trkM7_x n) ^ (2 / 3 : ℝ) / (12 * δ ^ 2) -
        (trkM7_x n) ^ (2 / 3 : ℝ) / (16 * δ ^ 2) =
        (trkM7_x n) ^ (2 / 3 : ℝ) / (48 * δ ^ 2) := by ring
    linarith [hden_upper, hdiff]
  have hA2_nonneg : 0 ≤ trkM7_A2 C₀ κ n δ := by
    unfold trkM7_A2
    have hp4 : 0 ≤ trkX2_posInt 4 := trkX2_posInt_nonneg 4
    have hA := hApos
    have hr := hrpos
    positivity
  have hA2_eq : trkM7_A2 C₀ κ n δ =
      8 * trkX2_posInt 4 * trkL_spatialConst C₀ κ *
        (trkM7_x n) ^ (1 / 3 : ℝ) / δ := by
    unfold trkM7_A2 trkM7_r trkM7_ell
    have hℓinv : ((trkM7_x n) ^ (-(1 / 3 : ℝ)))⁻¹ = (trkM7_x n) ^ (1 / 3 : ℝ) :=
      trkM7_inv_rpow_neg_third hxpos
    have hδne : δ ≠ 0 := hδpos.ne'
    have hℓne : (trkM7_x n) ^ (-(1 / 3 : ℝ)) ≠ 0 :=
      (Real.rpow_pos_of_pos hxpos _).ne'
    rw [div_eq_mul_inv, mul_inv, hℓinv]
    field_simp [hδne, hℓne]
  have hn_A2_le : (n : ℝ) * trkM7_A2 C₀ κ n δ ≤
      8 * trkX2_posInt 4 * trkL_spatialConst C₀ κ / δ *
        (trkM7_x n) ^ (4 / 3 : ℝ) := by
    rw [hA2_eq]
    have hp4 : 0 ≤ trkX2_posInt 4 := trkX2_posInt_nonneg 4
    have hnonneg : 0 ≤ 8 * trkX2_posInt 4 * trkL_spatialConst C₀ κ *
        (trkM7_x n) ^ (1 / 3 : ℝ) / δ := by positivity
    calc (n : ℝ) * (8 * trkX2_posInt 4 * trkL_spatialConst C₀ κ *
            (trkM7_x n) ^ (1 / 3 : ℝ) / δ)
        = (8 * trkX2_posInt 4 * trkL_spatialConst C₀ κ *
            (trkM7_x n) ^ (1 / 3 : ℝ) / δ) * (n : ℝ) := by ring
      _ ≤ (8 * trkX2_posInt 4 * trkL_spatialConst C₀ κ *
            (trkM7_x n) ^ (1 / 3 : ℝ) / δ) * trkM7_x n :=
          mul_le_mul_of_nonneg_left hn_le_x hnonneg
      _ = 8 * trkX2_posInt 4 * trkL_spatialConst C₀ κ / δ *
            (trkM7_x n) ^ (4 / 3 : ℝ) := by
          rw [hx43]; ring
  have hx43_ge_x : trkM7_x n ≤ (trkM7_x n) ^ (4 / 3 : ℝ) := by
    rw [hx43]
    calc trkM7_x n = trkM7_x n * 1 := (mul_one _).symm
      _ ≤ trkM7_x n * (trkM7_x n) ^ (1 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left hx13_ge1 hxpos.le
  have hnum_le : (n : ℝ) * (2 * trkM7_A2 C₀ κ n δ + 2 * C₀ ^ 2) ≤
      (16 * trkX2_posInt 4 * trkL_spatialConst C₀ κ / δ + 2 * C₀ ^ 2) *
        (trkM7_x n) ^ (4 / 3 : ℝ) := by
    have hp4 : 0 ≤ trkX2_posInt 4 := trkX2_posInt_nonneg 4
    have h1 : (n : ℝ) * (2 * trkM7_A2 C₀ κ n δ + 2 * C₀ ^ 2) =
        2 * ((n : ℝ) * trkM7_A2 C₀ κ n δ) + 2 * C₀ ^ 2 * (n : ℝ) := by ring
    have h2 : 2 * C₀ ^ 2 * (n : ℝ) ≤ 2 * C₀ ^ 2 * (trkM7_x n) ^ (4 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_left (hn_le_x.trans hx43_ge_x) (by positivity)
    have h3 : 2 * ((n : ℝ) * trkM7_A2 C₀ κ n δ) ≤
        2 * (8 * trkX2_posInt 4 * trkL_spatialConst C₀ κ / δ *
          (trkM7_x n) ^ (4 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_left hn_A2_le (by norm_num)
    calc (n : ℝ) * (2 * trkM7_A2 C₀ κ n δ + 2 * C₀ ^ 2)
        = 2 * ((n : ℝ) * trkM7_A2 C₀ κ n δ) + 2 * C₀ ^ 2 * (n : ℝ) := h1
      _ ≤ 2 * (8 * trkX2_posInt 4 * trkL_spatialConst C₀ κ / δ *
            (trkM7_x n) ^ (4 / 3 : ℝ)) +
          2 * C₀ ^ 2 * (trkM7_x n) ^ (4 / 3 : ℝ) := add_le_add h3 h2
      _ = (16 * trkX2_posInt 4 * trkL_spatialConst C₀ κ / δ + 2 * C₀ ^ 2) *
            (trkM7_x n) ^ (4 / 3 : ℝ) := by ring
  have hthr_sq_ge : (trkM7_x n) ^ (4 / 3 : ℝ) / (2304 * δ ^ 4) ≤
      (trkM7_x n * trkM7_t n δ / 2 / 3 -
        (n : ℝ) * (trkM7_pmax C₀ κ n δ * C₀ + trkM7_A1 C₀ κ n δ)) ^ 2 := by
    have hnon : 0 ≤ (trkM7_x n) ^ (2 / 3 : ℝ) / (48 * δ ^ 2) := by positivity
    have hsq := pow_le_pow_left₀ hnon hthr_ge 2
    have heq : ((trkM7_x n) ^ (2 / 3 : ℝ) / (48 * δ ^ 2)) ^ 2 =
        (trkM7_x n) ^ (4 / 3 : ℝ) / (2304 * δ ^ 4) := by
      rw [div_pow, trkM7_x_two_thirds_sq n]
      ring
    rwa [heq] at hsq
  have hqR_le : 3 * (((n : ℝ) * (2 * trkM7_A2 C₀ κ n δ + 2 * C₀ ^ 2)) /
      (trkM7_x n * trkM7_t n δ / 2 / 3 -
        (n : ℝ) * (trkM7_pmax C₀ κ n δ * C₀ + trkM7_A1 C₀ κ n δ)) ^ 2)
      ≤ 110592 * trkX2_posInt 4 * trkL_spatialConst C₀ κ * δ ^ 3 +
          13824 * C₀ ^ 2 * δ ^ 4 := by
    set thr := trkM7_x n * trkM7_t n δ / 2 / 3 -
      (n : ℝ) * (trkM7_pmax C₀ κ n δ * C₀ + trkM7_A1 C₀ κ n δ) with hthrdef
    have hthrpos : 0 < thr := hgap
    have hx43pos : 0 < (trkM7_x n) ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos hxpos _
    have hrec : 1 / thr ^ 2 ≤ 2304 * δ ^ 4 / (trkM7_x n) ^ (4 / 3 : ℝ) := by
      have hsq : (trkM7_x n) ^ (4 / 3 : ℝ) / (2304 * δ ^ 4) ≤ thr ^ 2 := by
        simpa [hthrdef] using hthr_sq_ge
      have hdpos : 0 < (trkM7_x n) ^ (4 / 3 : ℝ) / (2304 * δ ^ 4) := by positivity
      have h1 : 1 / thr ^ 2 ≤ 1 / ((trkM7_x n) ^ (4 / 3 : ℝ) / (2304 * δ ^ 4)) :=
        one_div_le_one_div_of_le hdpos hsq
      calc 1 / thr ^ 2 ≤ 1 / ((trkM7_x n) ^ (4 / 3 : ℝ) / (2304 * δ ^ 4)) := h1
        _ = 2304 * δ ^ 4 / (trkM7_x n) ^ (4 / 3 : ℝ) := by field_simp
    have h1 : (n : ℝ) * (2 * trkM7_A2 C₀ κ n δ + 2 * C₀ ^ 2) / thr ^ 2 =
        ((n : ℝ) * (2 * trkM7_A2 C₀ κ n δ + 2 * C₀ ^ 2)) * (1 / thr ^ 2) := by ring
    have hnum_nonneg : 0 ≤ (n : ℝ) * (2 * trkM7_A2 C₀ κ n δ + 2 * C₀ ^ 2) := by
      apply mul_nonneg (Nat.cast_nonneg n)
      have hA2n := hA2_nonneg
      have hsq : 0 ≤ C₀ ^ 2 := sq_nonneg C₀
      linarith
    have hfirst_nonneg : 0 ≤ (16 * trkX2_posInt 4 * trkL_spatialConst C₀ κ / δ +
        2 * C₀ ^ 2) * (trkM7_x n) ^ (4 / 3 : ℝ) := by
      apply mul_nonneg ?_ (Real.rpow_nonneg hxpos.le _)
      have hp4 : 0 ≤ trkX2_posInt 4 := trkX2_posInt_nonneg 4
      have hdiv : 0 ≤ 16 * trkX2_posInt 4 * trkL_spatialConst C₀ κ / δ :=
        div_nonneg (by positivity) hδpos.le
      linarith [sq_nonneg C₀]
    have hsecond_nonneg : 0 ≤ 2304 * δ ^ 4 / (trkM7_x n) ^ (4 / 3 : ℝ) :=
      div_nonneg (by positivity) (Real.rpow_nonneg hxpos.le _)
    have hbound : (n : ℝ) * (2 * trkM7_A2 C₀ κ n δ + 2 * C₀ ^ 2) / thr ^ 2 ≤
        36864 * trkX2_posInt 4 * trkL_spatialConst C₀ κ * δ ^ 3 +
          4608 * C₀ ^ 2 * δ ^ 4 := by
      calc (n : ℝ) * (2 * trkM7_A2 C₀ κ n δ + 2 * C₀ ^ 2) / thr ^ 2
          = ((n : ℝ) * (2 * trkM7_A2 C₀ κ n δ + 2 * C₀ ^ 2)) * (1 / thr ^ 2) := h1
        _ ≤ ((16 * trkX2_posInt 4 * trkL_spatialConst C₀ κ / δ + 2 * C₀ ^ 2) *
              (trkM7_x n) ^ (4 / 3 : ℝ)) * (2304 * δ ^ 4 / (trkM7_x n) ^ (4 / 3 : ℝ)) :=
            mul_le_mul hnum_le hrec (by positivity : 0 ≤ 1 / thr ^ 2) hfirst_nonneg
        _ = (16 * trkX2_posInt 4 * trkL_spatialConst C₀ κ / δ + 2 * C₀ ^ 2) *
              (2304 * δ ^ 4) := by
            field_simp [hx43pos.ne']
        _ = 36864 * trkX2_posInt 4 * trkL_spatialConst C₀ κ * δ ^ 3 +
              4608 * C₀ ^ 2 * δ ^ 4 := by
            field_simp
            ring
    calc 3 * ((n : ℝ) * (2 * trkM7_A2 C₀ κ n δ + 2 * C₀ ^ 2) / thr ^ 2)
        ≤ 3 * (36864 * trkX2_posInt 4 * trkL_spatialConst C₀ κ * δ ^ 3 +
            4608 * C₀ ^ 2 * δ ^ 4) :=
          mul_le_mul_of_nonneg_left hbound (by norm_num)
      _ = 110592 * trkX2_posInt 4 * trkL_spatialConst C₀ κ * δ ^ 3 +
            13824 * C₀ ^ 2 * δ ^ 4 := by ring
  -- combine the smallness bounds
  have hn_pmax : (n : ℝ) * trkM7_pmax C₀ κ n δ ≤ 1 / 16 := by
    have h1 : (n : ℝ) * trkM7_pmax C₀ κ n δ =
        (trkL_spatialConst C₀ κ * (4 * Real.pi / 3) * δ ^ 3) *
          ((n : ℝ) * (trkM7_x n)⁻¹) := by
      unfold trkM7_pmax
      rw [hr3]
      ring
    have hnn : 0 ≤ trkL_spatialConst C₀ κ * (4 * Real.pi / 3) * δ ^ 3 := by positivity
    calc (n : ℝ) * trkM7_pmax C₀ κ n δ
        = (trkL_spatialConst C₀ κ * (4 * Real.pi / 3) * δ ^ 3) *
            ((n : ℝ) * (trkM7_x n)⁻¹) := h1
      _ ≤ (trkL_spatialConst C₀ κ * (4 * Real.pi / 3) * δ ^ 3) * 1 :=
          mul_le_mul_of_nonneg_left hnxinv_le1 hnn
      _ = trkM7_Cb C₀ κ * δ ^ 3 := by unfold trkM7_Cb; ring
      _ ≤ 1 / 16 := hR4
  have hKi1 : 110592 * trkX2_posInt 4 * trkL_spatialConst C₀ κ ≤ trkM7_K C₀ κ := by
    unfold trkM7_K trkM7_Cb
    have hp4 : 0 ≤ trkX2_posInt 4 := trkX2_posInt_nonneg 4
    have hA := hApos
    have hrest : 0 ≤ 8 * C₀ + 192 * Real.pi * trkL_spatialConst C₀ κ +
        48 * (trkL_spatialConst C₀ κ * (4 * Real.pi / 3)) * C₀ +
        trkL_spatialConst C₀ κ * (4 * Real.pi / 3) + 13824 * C₀ ^ 2 + 1 := by
      positivity
    linarith
  have hKi2 : 13824 * C₀ ^ 2 ≤ trkM7_K C₀ κ := by
    unfold trkM7_K trkM7_Cb
    have hp4 : 0 ≤ trkX2_posInt 4 := trkX2_posInt_nonneg 4
    have hA := hApos
    have hrest : 0 ≤ 8 * C₀ + 192 * Real.pi * trkL_spatialConst C₀ κ +
        48 * (trkL_spatialConst C₀ κ * (4 * Real.pi / 3)) * C₀ +
        trkL_spatialConst C₀ κ * (4 * Real.pi / 3) +
        110592 * trkX2_posInt 4 * trkL_spatialConst C₀ κ + 1 := by
      positivity
    linarith
  have hp4n : 0 ≤ trkX2_posInt 4 := trkX2_posInt_nonneg 4
  have hm1 := trkM7_monomial_le (K := trkM7_K C₀ κ)
    (Ki := 110592 * trkX2_posInt 4 * trkL_spatialConst C₀ κ) (δ := δ) (e := 3)
    hKpos (by positivity) hKi1 hδpos hδ1 hδK (by norm_num)
  have hm2 := trkM7_monomial_le (K := trkM7_K C₀ κ)
    (Ki := 13824 * C₀ ^ 2) (δ := δ) (e := 4)
    hKpos (by positivity) hKi2 hδpos hδ1 hδK (by norm_num)
  have hsmall_main : 3 * (((n : ℝ) * (2 * trkM7_A2 C₀ κ n δ + 2 * C₀ ^ 2)) /
      (trkM7_x n * trkM7_t n δ / 2 / 3 -
        (n : ℝ) * (trkM7_pmax C₀ κ n δ * C₀ + trkM7_A1 C₀ κ n δ)) ^ 2) ≤ 1 / 8 := by
    have hq1 : 110592 * trkX2_posInt 4 * trkL_spatialConst C₀ κ * δ ^ 3 ≤ 1 / 16 := hm1
    have hq2 : 13824 * C₀ ^ 2 * δ ^ 4 ≤ 1 / 16 := hm2
    linarith
  refine ⟨hrpos, hrle1, htpos, hpmax1, hnum, hgap, ?_⟩
  linarith

end VPFPChaos.Tracking.M7
