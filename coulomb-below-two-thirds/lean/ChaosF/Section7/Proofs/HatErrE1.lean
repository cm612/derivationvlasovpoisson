module

public import ChaosF.Section7.Proofs.HatErrA

/-! # hat_error piece (E1): the Coulomb kernel separates comparable points -/

@[expose] public section

namespace ChaosF

namespace S7

/-- (E1) For `x, y ≠ 0` with `κ‖x‖ ≤ ‖x - y‖`, the Coulomb kernel `z ↦ ‖z‖⁻³ z` satisfies
`κ/3 · ‖x‖⁻² ≤ ‖K x - K y‖`. -/
theorem hte_coulomb_inj {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x y : V)
    (hx : x ≠ 0) (hy : y ≠ 0) (κ : ℝ) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hd : κ * ‖x‖ ≤ ‖x - y‖) :
    κ / 3 * (‖x‖ ^ 2)⁻¹ ≤ ‖(‖x‖ ^ 3)⁻¹ • x - (‖y‖ ^ 3)⁻¹ • y‖ := by
  have ha : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hb : 0 < ‖y‖ := norm_pos_iff.mpr hy
  set a := ‖x‖ with hadef
  set b := ‖y‖ with hbdef
  set p := inner ℝ x y with hp
  have hQ : ‖(a ^ 3)⁻¹ • x - (b ^ 3)⁻¹ • y‖ ^ 2 = (a ^ 3)⁻¹ ^ 2 * a ^ 2 + (b ^ 3)⁻¹ ^ 2 * b ^ 2
      - 2 * ((a ^ 3)⁻¹ * (b ^ 3)⁻¹) * p := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_of_nonneg (inv_nonneg.2 (by positivity)), Real.norm_of_nonneg (inv_nonneg.2 (by positivity))]
    ring
  have hD : ‖x - y‖ ^ 2 = a ^ 2 + b ^ 2 - 2 * p := by
    rw [norm_sub_sq_real]; ring
  have hδ : (κ * a) ^ 2 ≤ ‖x - y‖ ^ 2 := pow_le_pow_left₀ (by positivity) hd 2
  have hid : ‖(a ^ 3)⁻¹ • x - (b ^ 3)⁻¹ • y‖ ^ 2 =
      (b - a) ^ 2 * (a ^ 2 + a * b + b ^ 2) / (a ^ 4 * b ^ 4) + ‖x - y‖ ^ 2 / (a ^ 3 * b ^ 3) := by
    rw [hQ, hD]
    field_simp
    ring
  have hkey : (κ / 3 * (a ^ 2)⁻¹) ^ 2 ≤ ‖(a ^ 3)⁻¹ • x - (b ^ 3)⁻¹ • y‖ ^ 2 := by
    rw [hid]
    rcases le_total (2 * a) b with h2 | h2
    · have h1 : 1 / (4 * a ^ 4) ≤ (b - a) ^ 2 * (a ^ 2 + a * b + b ^ 2) / (a ^ 4 * b ^ 4) := by
        have hA : b ^ 2 ≤ 4 * (b - a) ^ 2 := by nlinarith
        have hB : b ^ 2 ≤ a ^ 2 + a * b + b ^ 2 := by nlinarith [mul_pos ha hb]
        have hC : b ^ 4 ≤ 4 * (b - a) ^ 2 * (a ^ 2 + a * b + b ^ 2) := by
          nlinarith [mul_le_mul hA hB (sq_nonneg b) (by positivity)]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hC (pow_nonneg ha.le 4)]
      have h3 : (κ / 3 * (a ^ 2)⁻¹) ^ 2 ≤ 1 / (4 * a ^ 4) := by
        have : (κ / 3 * (a ^ 2)⁻¹) ^ 2 = κ ^ 2 / 9 * (a ^ 4)⁻¹ := by
          field_simp <;> norm_num
        rw [this, one_div, mul_inv]
        have hA : 0 ≤ (a ^ 4)⁻¹ := by positivity
        nlinarith [mul_nonneg hA (sub_nonneg.2 (show κ ^ 2 ≤ 1 by nlinarith))]
      have h4 : 0 ≤ ‖x - y‖ ^ 2 / (a ^ 3 * b ^ 3) := by positivity
      linarith
    · have h5 : κ ^ 2 * a ^ 2 ≤ ‖x - y‖ ^ 2 := by nlinarith [hδ]
      have h6 : a ^ 3 * b ^ 3 ≤ 8 * a ^ 6 := by
        have : b ^ 3 ≤ (2 * a) ^ 3 := pow_le_pow_left₀ hb.le h2 3
        nlinarith [pow_pos ha 3]
      have h7 : κ ^ 2 * a ^ 2 / (8 * a ^ 6) ≤ ‖x - y‖ ^ 2 / (a ^ 3 * b ^ 3) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left h6 (sq_nonneg ‖x - y‖), h5,
          mul_le_mul_of_nonneg_left h5 (by positivity : (0:ℝ) ≤ a ^ 3 * b ^ 3)]
      have h8 : (κ / 3 * (a ^ 2)⁻¹) ^ 2 ≤ κ ^ 2 * a ^ 2 / (8 * a ^ 6) := by
        have : (κ / 3 * (a ^ 2)⁻¹) ^ 2 = κ ^ 2 / 9 / a ^ 4 := by field_simp <;> norm_num
        rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
        have hκ2 : 0 ≤ κ ^ 2 := by positivity
        nlinarith [mul_nonneg hκ2 (pow_nonneg ha.le 6), mul_nonneg (mul_nonneg hκ2 (pow_nonneg ha.le 4)) (sq_nonneg a)]
      have h9 : 0 ≤ (b - a) ^ 2 * (a ^ 2 + a * b + b ^ 2) / (a ^ 4 * b ^ 4) := by positivity
      linarith
  have hL : 0 ≤ κ / 3 * (a ^ 2)⁻¹ := by positivity
  exact (pow_le_pow_iff_left₀ hL (norm_nonneg _) two_ne_zero).mp hkey

/-- (E1) Corollary: for `x, y ≠ 0` with `‖x‖/2 < ‖x - y‖`, `‖x‖⁻² ≤ 6 (‖K X - K x‖ + ‖K X - K y‖)` for every `X`. -/
theorem hte_cross {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (X x y : V)
    (hx : x ≠ 0) (hy : y ≠ 0) (h : ‖x‖ / 2 < ‖x - y‖) :
    (‖x‖ ^ 2)⁻¹ ≤ 6 * (‖(‖X‖ ^ 3)⁻¹ • X - (‖x‖ ^ 3)⁻¹ • x‖ + ‖(‖X‖ ^ 3)⁻¹ • X - (‖y‖ ^ 3)⁻¹ • y‖) := by
  have h1 := hte_coulomb_inj x y hx hy (1 / 2) (by norm_num) (by norm_num) (by linarith)
  have h2 : ‖(‖x‖ ^ 3)⁻¹ • x - (‖y‖ ^ 3)⁻¹ • y‖ ≤
      ‖(‖X‖ ^ 3)⁻¹ • X - (‖x‖ ^ 3)⁻¹ • x‖ + ‖(‖X‖ ^ 3)⁻¹ • X - (‖y‖ ^ 3)⁻¹ • y‖ := by
    have : (‖x‖ ^ 3)⁻¹ • x - (‖y‖ ^ 3)⁻¹ • y =
        ((‖X‖ ^ 3)⁻¹ • X - (‖y‖ ^ 3)⁻¹ • y) - ((‖X‖ ^ 3)⁻¹ • X - (‖x‖ ^ 3)⁻¹ • x) := by abel
    rw [this]
    calc _ ≤ ‖(‖X‖ ^ 3)⁻¹ • X - (‖y‖ ^ 3)⁻¹ • y‖ + ‖(‖X‖ ^ 3)⁻¹ • X - (‖x‖ ^ 3)⁻¹ • x‖ := norm_sub_le _ _
      _ = _ := add_comm _ _
  have h3 : (‖x‖ ^ 2)⁻¹ ≤ 6 * ‖(‖x‖ ^ 3)⁻¹ • x - (‖y‖ ^ 3)⁻¹ • y‖ := by
    have h1' : (1 / 2 : ℝ) / 3 * (‖x‖ ^ 2)⁻¹ = (‖x‖ ^ 2)⁻¹ / 6 := by ring
    rw [h1'] at h1
    linarith
  linarith

end S7

end ChaosF
