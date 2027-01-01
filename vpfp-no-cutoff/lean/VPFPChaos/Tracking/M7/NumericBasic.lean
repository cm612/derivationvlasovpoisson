module

public import VPFPChaos.Tracking.M7.PowerArith
public import VPFPChaos.Tracking.M7.SingleTag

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

/-- The ball upper-bound constant `C_b = A (4π/3)`. -/
noncomputable def trkM7_Cb (C₀ κ : ℝ) : ℝ :=
  trkL_spatialConst C₀ κ * (4 * Real.pi / 3)

/-- The sum of all constants controlling the smallness conditions on `δ`. -/
noncomputable def trkM7_K (C₀ κ : ℝ) : ℝ :=
  8 * C₀ + 192 * Real.pi * trkL_spatialConst C₀ κ +
    48 * trkM7_Cb C₀ κ * C₀ + trkM7_Cb C₀ κ +
    110592 * trkX2_posInt 4 * trkL_spatialConst C₀ κ + 13824 * C₀ ^ 2 + 1

/-- The explicit small-scale threshold for `δ`. -/
noncomputable def trkM7_delta0 (C₀ κ : ℝ) : ℝ :=
  1 / (16 * trkM7_K C₀ κ)

/-- The numerical scale constant is positive. -/
lemma trkM7_K_pos {C₀ κ : ℝ} (hC₀ : 0 < C₀) (hκ : 0 < κ) : 0 < trkM7_K C₀ κ := by
  unfold trkM7_K trkM7_Cb
  have hA : 0 < trkL_spatialConst C₀ κ := trkM7_spatialConst_pos hC₀ hκ
  have hp4 : 0 ≤ trkX2_posInt 4 := trkX2_posInt_nonneg 4
  have hpipos : 0 < Real.pi := Real.pi_pos
  positivity

/-- The admissible scale `δ₀` is positive. -/
lemma trkM7_delta0_pos {C₀ κ : ℝ} (hC₀ : 0 < C₀) (hκ : 0 < κ) :
    0 < trkM7_delta0 C₀ κ := by
  unfold trkM7_delta0
  have := trkM7_K_pos hC₀ hκ
  positivity

/-- The numerical scale constant is at least one. -/
lemma trkM7_K_ge_one {C₀ κ : ℝ} (hC₀ : 0 < C₀) (hκ : 0 < κ) :
    1 ≤ trkM7_K C₀ κ := by
  have hA : 0 < trkL_spatialConst C₀ κ := trkM7_spatialConst_pos hC₀ hκ
  have hp4 : 0 ≤ trkX2_posInt 4 := trkX2_posInt_nonneg 4
  have hrest : 0 ≤ 8 * C₀ + 192 * Real.pi * trkL_spatialConst C₀ κ +
      48 * (trkL_spatialConst C₀ κ * (4 * Real.pi / 3)) * C₀ +
      trkL_spatialConst C₀ κ * (4 * Real.pi / 3) +
      110592 * trkX2_posInt 4 * trkL_spatialConst C₀ κ + 13824 * C₀ ^ 2 := by
    positivity
  unfold trkM7_K trkM7_Cb
  linarith

/-- The admissible scale `δ₀` is at most one. -/
lemma trkM7_delta0_le_one {C₀ κ : ℝ} (hC₀ : 0 < C₀) (hκ : 0 < κ) :
    trkM7_delta0 C₀ κ ≤ 1 := by
  unfold trkM7_delta0
  have hK := trkM7_K_pos hC₀ hκ
  have hK1 := trkM7_K_ge_one hC₀ hκ
  rw [div_le_one (by positivity)]
  linarith

/-- Every monomial `K_i δ^e` with `K_i ≤ K`, `e ≥ 1` and `δ ≤ 1/(16K)` is at most `1/16`. -/
lemma trkM7_monomial_le {K Ki δ : ℝ} {e : ℕ} (hK : 0 < K) (_hKi : 0 ≤ Ki) (hKiK : Ki ≤ K)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδK : δ ≤ 1 / (16 * K)) (he : 1 ≤ e) :
    Ki * δ ^ e ≤ 1 / 16 := by
  have hδe : δ ^ e ≤ δ := by
    have heq : δ ^ e = δ * δ ^ (e - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel he]
    rw [heq]
    have hpow : δ ^ (e - 1) ≤ 1 := pow_le_one₀ hδ0.le hδ1
    calc δ * δ ^ (e - 1) ≤ δ * 1 := mul_le_mul_of_nonneg_left hpow hδ0.le
      _ = δ := mul_one δ
  have hKδ : K * δ ≤ 1 / 16 := by
    calc K * δ ≤ K * (1 / (16 * K)) := mul_le_mul_of_nonneg_left hδK hK.le
      _ = 1 / 16 := by field_simp
  calc Ki * δ ^ e ≤ K * δ ^ e := mul_le_mul_of_nonneg_right hKiK (pow_nonneg hδ0.le e)
    _ ≤ K * δ := mul_le_mul_of_nonneg_left hδe hK.le
    _ ≤ 1 / 16 := hKδ

/-- The reference scale `x = N = n + 2` as a real number. -/
noncomputable def trkM7_x (n : ℕ) : ℝ := ((n + 2 : ℕ) : ℝ)
/-- The scale `ℓ = N^{-1/3}`. -/
noncomputable def trkM7_ell (n : ℕ) : ℝ := (trkM7_x n) ^ (-(1 / 3 : ℝ))
/-- The radius `r = δ ℓ`. -/
noncomputable def trkM7_r (n : ℕ) (δ : ℝ) : ℝ := δ * trkM7_ell n
/-- The force threshold `t = ℓ / δ²`. -/
noncomputable def trkM7_t (n : ℕ) (δ : ℝ) : ℝ := trkM7_ell n / (2 * δ ^ 2)
/-- The ball first-moment constant `A₁`. -/
noncomputable def trkM7_A1 (C₀ κ : ℝ) (n : ℕ) (δ : ℝ) : ℝ :=
  trkL_spatialConst C₀ κ * (8 * Real.pi * trkM7_r n δ)
/-- The exterior second-moment constant `A₂`. -/
noncomputable def trkM7_A2 (C₀ κ : ℝ) (n : ℕ) (δ : ℝ) : ℝ :=
  trkL_spatialConst C₀ κ * (8 * trkX2_posInt 4 / trkM7_r n δ)
/-- The ball-density constant `pmax`. -/
noncomputable def trkM7_pmax (C₀ κ : ℝ) (n : ℕ) (δ : ℝ) : ℝ :=
  trkL_spatialConst C₀ κ * (4 * Real.pi / 3) * (trkM7_r n δ) ^ 3

/-- The particle scale is at least one. -/
lemma trkM7_x_ge_one (n : ℕ) : 1 ≤ trkM7_x n := by
  unfold trkM7_x
  exact_mod_cast (by omega : 1 ≤ n + 2)

/-- The particle scale is positive. -/
lemma trkM7_x_pos (n : ℕ) : 0 < trkM7_x n := lt_of_lt_of_le zero_lt_one (trkM7_x_ge_one n)

/-- The inverse-cube-root scale is positive. -/
lemma trkM7_ell_pos (n : ℕ) : 0 < trkM7_ell n :=
  Real.rpow_pos_of_pos (trkM7_x_pos n) _

/-- The inverse-cube-root scale is at most one. -/
lemma trkM7_ell_n_le_one (n : ℕ) : trkM7_ell n ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (trkM7_x_ge_one n) (by norm_num)

/-- The cube of the inverse-cube-root scale is the inverse particle count. -/
lemma trkM7_ell_cube (n : ℕ) : (trkM7_ell n) ^ 3 = (trkM7_x n)⁻¹ :=
  trkM7_rpow_neg_third_cube (trkM7_x_pos n)

/-- The two-thirds power of the particle scale factors as stated. -/
lemma trkM7_x_two_thirds (n : ℕ) :
    (trkM7_x n) ^ (2 / 3 : ℝ) = trkM7_x n * trkM7_ell n :=
  trkM7_rpow_two_thirds (trkM7_x_pos n)

/-- The four-thirds power of the particle scale factors as stated. -/
lemma trkM7_x_four_thirds (n : ℕ) :
    (trkM7_x n) ^ (4 / 3 : ℝ) = trkM7_x n * (trkM7_x n) ^ (1 / 3 : ℝ) :=
  trkM7_rpow_four_thirds (trkM7_x_pos n)

/-- Squaring the two-thirds power gives the four-thirds power. -/
lemma trkM7_x_two_thirds_sq (n : ℕ) :
    ((trkM7_x n) ^ (2 / 3 : ℝ)) ^ 2 = (trkM7_x n) ^ (4 / 3 : ℝ) := by
  rw [← Real.rpow_natCast ((trkM7_x n) ^ (2 / 3 : ℝ)) 2, ← Real.rpow_mul (trkM7_x_pos n).le]
  norm_num


end VPFPChaos.Tracking.M7
