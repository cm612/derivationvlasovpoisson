module

public import ChaosF.Section7.Proofs.MktFourD

/-! # Job MKt, last part of `mkt_fourth`: the weights and the cost of one class (pure real algebra)

`mkt_W_eq`: on the classes of `E` (the ordering `ε 2^a ≤ 2 ε 2^b`) the weight `W e` is four times the
weight `2 N⁻¹ / (r u)` of `mkt_class_total` with `r = rr/4`, `u = uu`.
`mkt_cls_bd`: the cost of one class, with the weight `W e`, is at most `4 · 131072 · C L⁴ D · (N τ z' f') √(h/N)`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set Classical

/-- The weight of a class of `E`: `W = 4 · 2N⁻¹/(r u)` with `r = ε x/2`, `u = 4 ε y / h` (`x = 2^a`, `y = 2^b`). -/
theorem mkt_W_eq (N h ε x y : ℝ) (hε : 0 < ε) (hh : 0 < h) (hx : 0 < x) (hy : 0 < y)
    (hxy : ε * x ≤ 2 * (ε * y)) :
    2 * N⁻¹ / ((ε * x / 2) * (ε / h * y)) =
      4 * (2 * N⁻¹ / ((2 * (ε * x) / 4) * max (4 * (ε / h * y)) (2 * (ε * x) / h))) := by
  have hle : 2 * (ε * x) / h ≤ 4 * (ε / h * y) := by
    have e : 4 * (ε / h * y) = 4 * (ε * y) / h := by ring
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) hh.le
  rw [max_eq_left hle]
  have hε' : ε ≠ 0 := hε.ne'
  have hh' : h ≠ 0 := hh.ne'
  have hx' : x ≠ 0 := hx.ne'
  have hy' : y ≠ 0 := hy.ne'
  field_simp
  ring

/-- **Cost of one class**: the class `(rc, uc)` with the weight `W = 4 · 2N⁻¹/((rc/4) uc)` and the count
`cnt` of `mkt_four_class` (with `8h'` the window and `h` the height) is at most `4` times the bound of
`mkt_class_total`. -/
theorem mkt_cls_bd (N h h' R τ z' rc uc C₀ L4 D cnt W : ℝ) (hN : 0 < N) (hh : 0 < h) (hrc : 0 < rc)
    (huc : 0 < uc) (hτ : 0 ≤ τ) (hz : 0 < z') (hR : 0 < R) (hh' : 0 ≤ h') (hD : 0 ≤ D) (hL : 0 ≤ L4)
    (hC : 0 ≤ C₀) (hrd : rc / 4 ≤ (N * h) ^ (-(1 / 2 : ℝ))) (hWe : W = 4 * (2 * N⁻¹ / ((rc / 4) * uc)))
    (hcnt : cnt ≤ C₀ * L4 * ((z' / R) ^ 2 * (N ^ 4 * (τ * R ^ 2) * (8 * h' * R ^ 2) *
      (h * rc ^ 2 * (uc * min 1 (uc ^ 3))))) * D) :
    2 * (N⁻¹ / z') * (W * cnt) ≤
      4 * (131072 * (C₀ * L4 * D) * ((N * τ * z' * (N * h' * R ^ 2)) * Real.sqrt (N⁻¹ * h))) := by
  have hr : 0 < rc / 4 := by positivity
  have hA := mkt_class_total N h (rc / 4) uc τ z' R h' L4 D C₀ hN hh hr huc hτ hz hR hh' hD hL hC hrd
  have e4 : 4 * (rc / 4) = rc := by ring
  rw [e4] at hA
  have hmin : uc * min 1 (uc ^ 3) ≤ 4 * uc * min 1 ((4 * uc) ^ 3) := by
    have h1 : min 1 (uc ^ 3) ≤ min 1 ((4 * uc) ^ 3) :=
      min_le_min_left _ (pow_le_pow_left₀ huc.le (by linarith) 3)
    have h2 : 0 ≤ min 1 (uc ^ 3) := le_min zero_le_one (by positivity)
    calc uc * min 1 (uc ^ 3) ≤ (4 * uc) * min 1 ((4 * uc) ^ 3) :=
          mul_le_mul (by linarith) h1 h2 (by positivity)
      _ = 4 * uc * min 1 ((4 * uc) ^ 3) := rfl
  have hX : h * rc ^ 2 * (uc * min 1 (uc ^ 3)) ≤ h * rc ^ 2 * (4 * uc) * min 1 ((4 * uc) ^ 3) := by
    calc h * rc ^ 2 * (uc * min 1 (uc ^ 3)) ≤ h * rc ^ 2 * (4 * uc * min 1 ((4 * uc) ^ 3)) :=
          mul_le_mul_of_nonneg_left hmin (by positivity)
      _ = h * rc ^ 2 * (4 * uc) * min 1 ((4 * uc) ^ 3) := by ring
  have hcnt2 : cnt ≤ C₀ * L4 * ((z' / R) ^ 2 * (N ^ 4 * (τ * R ^ 2) * (8 * h' * R ^ 2) *
      (h * rc ^ 2 * (4 * uc) * min 1 ((4 * uc) ^ 3)))) * D := by
    refine hcnt.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hD
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC hL)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact mul_le_mul_of_nonneg_left hX (by positivity)
  have hW0 : 0 ≤ W := by rw [hWe]; positivity
  have hW' : 2 * (N⁻¹ / z') * (W * cnt) ≤
      2 * (N⁻¹ / z') * (W * (C₀ * L4 * ((z' / R) ^ 2 * (N ^ 4 * (τ * R ^ 2) * (8 * h' * R ^ 2) *
      (h * rc ^ 2 * (4 * uc) * min 1 ((4 * uc) ^ 3)))) * D)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcnt2 hW0) (by positivity)
  calc 2 * (N⁻¹ / z') * (W * cnt)
      ≤ 2 * (N⁻¹ / z') * (W * (C₀ * L4 * ((z' / R) ^ 2 * (N ^ 4 * (τ * R ^ 2) * (8 * h' * R ^ 2) *
      (h * rc ^ 2 * (4 * uc) * min 1 ((4 * uc) ^ 3)))) * D)) := hW'
    _ = 4 * (2 * (N⁻¹ / z') * ((2 * N⁻¹ / ((rc / 4) * uc)) * (C₀ * L4 * ((z' / R) ^ 2 *
      (N ^ 4 * (τ * R ^ 2) * (8 * h' * R ^ 2) * (h * rc ^ 2 * (4 * uc) * min 1 ((4 * uc) ^ 3)))) * D))) := by
        rw [hWe]; ring
    _ ≤ 4 * (131072 * (C₀ * L4 * D) * ((N * τ * z' * (N * h' * R ^ 2)) * Real.sqrt (N⁻¹ * h))) :=
        mul_le_mul_of_nonneg_left hA (by norm_num)

end ChaosF.Proofs
