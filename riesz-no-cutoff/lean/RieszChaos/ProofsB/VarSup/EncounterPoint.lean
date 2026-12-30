module

public import RieszChaos.Setting.Prelude

@[expose] public section

namespace RieszChaos.ProofsB

/-- Pointwise separation and force bounds for a perturbed transverse encounter. -/
theorem varSup_encounter_point {α r s θ : ℝ} (hα : 2 < α ∧ α < 3) (hr : 0 < r)
    (hθ : 0 ≤ θ) (ht : θ ≤ 1 / 100) (e w A Y : Pos) (he : ‖e‖ = 1)
    (hw : ‖w‖ = 2) (hor : inner ℝ e w = 0) (ha : ‖A - (2 : ℝ) • e‖ ≤ θ)
    (hy : ‖Y - (r • e + s • w)‖ ≤ θ * (r + |s|)) :
    (r + |s|) / 4 ≤ ‖Y‖ ∧
      r * (r + |s|) ^ (-(1 + α)) / 256 - 2048 * θ * (r + |s|) ^ (-α) ≤
        inner ℝ A (rieszKernel α Y) := by
  let q := r + |s|
  let X := r • e + s • w
  change ‖Y - X‖ ≤ θ * q at hy
  change q / 4 ≤ ‖Y‖ ∧
    r * q ^ (-(1 + α)) / 256 - 2048 * θ * q ^ (-α) ≤ inner ℝ A (rieszKernel α Y)
  have hq : 0 < q := add_pos_of_pos_of_nonneg hr (abs_nonneg s)
  have hre : inner ℝ w e = 0 := by rwa [real_inner_comm]
  have hXsq : ‖X‖ ^ 2 = r ^ 2 + 4 * |s| ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [X, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hor, hre, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_eq_abs, abs_of_pos hr, he, hw]
    ring
  have hXlower : q / 2 ≤ ‖X‖ := by
    apply (sq_le_sq₀ (by positivity) (norm_nonneg X)).mp
    rw [hXsq]
    dsimp [q]
    nlinarith [sq_nonneg (r - |s|), sq_nonneg r, sq_nonneg |s|]
  have hXupper : ‖X‖ ≤ 2 * q := by
    calc
      ‖X‖ ≤ ‖r • e‖ + ‖s • w‖ := norm_add_le _ _
      _ ≤ 2 * q := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, he, hw,
          abs_of_pos hr]
        dsimp [q]
        linarith
  have hperturb : θ * q ≤ q / 100 := by
    calc
      θ * q ≤ (1 / 100) * q := mul_le_mul_of_nonneg_right ht hq.le
      _ = q / 100 := by ring
  have hYlower : q / 4 ≤ ‖Y‖ := by
    have h := norm_sub_norm_le X Y
    rw [norm_sub_rev X Y] at h
    linarith
  have hYupper : ‖Y‖ ≤ 4 * q := by
    have h := norm_sub_norm_le Y X
    linarith
  refine ⟨hYlower, ?_⟩
  have hnY : 0 < ‖Y‖ := lt_of_lt_of_le (by positivity) hYlower
  have hYne : Y ≠ 0 := norm_pos_iff.mp hnY
  have hinnerX : inner ℝ ((2 : ℝ) • e) X = 2 * r := by
    simp [X, inner_add_right, real_inner_smul_left, real_inner_smul_right, he, hor, mul_comm]
  have hnorme : ‖(2 : ℝ) • e‖ = 2 := by
    rw [norm_smul, Real.norm_eq_abs, he]
    norm_num
  have hskipA : |inner ℝ (A - (2 : ℝ) • e) Y| ≤ θ * (4 * q) :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul ha hYupper (norm_nonneg Y) hθ)
  have hskipY : |inner ℝ ((2 : ℝ) • e) (Y - X)| ≤ 2 * (θ * q) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hnorme]
    exact mul_le_mul_of_nonneg_left hy (by norm_num)
  have hinnerY : 2 * r - 6 * θ * q ≤ inner ℝ A Y := by
    have hleft := (abs_le.mp hskipA).1
    have hright := (abs_le.mp hskipY).1
    rw [inner_sub_left] at hleft
    rw [inner_sub_right, hinnerX] at hright
    linarith
  have hexp : -(1 + α) ≤ 0 := by linarith [hα.1]
  have hfour : (4 : ℝ) ^ (1 + α) ≤ 256 := by
    calc
      (4 : ℝ) ^ (1 + α) ≤ (4 : ℝ) ^ (4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hα.2])
      _ = 256 := by norm_num
  have hfour_pos : 0 < (4 : ℝ) ^ (1 + α) := by positivity
  have hpowLower : q ^ (-(1 + α)) / 256 ≤ ‖Y‖ ^ (-(1 + α)) := by
    calc
      q ^ (-(1 + α)) / 256 ≤ q ^ (-(1 + α)) * ((4 : ℝ) ^ (1 + α))⁻¹ := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ hfour_pos hfour) (by positivity)
      _ = (4 * q) ^ (-(1 + α)) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hq.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]
        ring
      _ ≤ ‖Y‖ ^ (-(1 + α)) := Real.rpow_le_rpow_of_nonpos hnY hYupper hexp
  have hpowUpper : ‖Y‖ ^ (-(1 + α)) ≤ q ^ (-(1 + α)) * 256 := by
    calc
      ‖Y‖ ^ (-(1 + α)) ≤ (q / 4) ^ (-(1 + α)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hYlower hexp
      _ = q ^ (-(1 + α)) * (4 : ℝ) ^ (1 + α) := by
        rw [Real.div_rpow hq.le (by norm_num : (0 : ℝ) ≤ 4),
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), div_inv_eq_mul]
      _ ≤ q ^ (-(1 + α)) * 256 := mul_le_mul_of_nonneg_left hfour (by positivity)
  have hqpow : q * q ^ (-(1 + α)) = q ^ (-α) := by
    calc
      q * q ^ (-(1 + α)) = q ^ (1 + (-(1 + α))) := by
        rw [Real.rpow_add hq, Real.rpow_one]
      _ = q ^ (-α) := by
        congr 1
        ring
  have herror :
      (6 * θ * q) * ‖Y‖ ^ (-(1 + α)) ≤ 2048 * θ * q ^ (-α) := by
    calc
      _ ≤ (6 * θ * q) * (q ^ (-(1 + α)) * 256) :=
        mul_le_mul_of_nonneg_left hpowUpper (by positivity)
      _ = 1536 * θ * q ^ (-α) := by rw [← hqpow]; ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num) hθ) (by positivity)
  have hmain :
      r * q ^ (-(1 + α)) / 256 ≤ (2 * r) * ‖Y‖ ^ (-(1 + α)) := by
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left hpowLower hr.le).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hscaled := mul_le_mul_of_nonneg_right hinnerY
    (Real.rpow_nonneg (norm_nonneg Y) (-(1 + α)))
  rw [rieszKernel_of_ne_zero α hYne, real_inner_smul_right]
  linarith only [hscaled, hmain, herror, mul_comm (inner ℝ A Y) (‖Y‖ ^ (-(1 + α))),
    sub_mul (2 * r) (6 * θ * q) (‖Y‖ ^ (-(1 + α)))]

end RieszChaos.ProofsB
