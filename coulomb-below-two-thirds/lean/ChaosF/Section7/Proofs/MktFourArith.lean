module

public import ChaosF.Section7.Proofs.MktArith

/-! # Job MKt, step (4) arithmetic: one class of quadruples

For a class with near scale `r` (the radius of the near pair is `2 r_a = 4 r`, so `r = r_a/2`) and speed `u`
(`U = 4u`), the weight of a near pair is `4q/(r_a u) = 2q/(r u)`.  Counting the quadruples of the class with the
bound of `mkt_four_class` (window `h` for the near pair, `8h'` for the marked visit, `τ` for the coarse visit) and
the shell factor `2 q/z'` of `tasm_sum_shell` gives a term bounded by the class sum `mkt_class_sum`. -/

@[expose] public section

namespace ChaosF.Proofs

/-- `min(1, (4u)³)` is at most `64 min(1, u³)`. -/
theorem mkt_min_four (u : ℝ) (hu : 0 ≤ u) : min 1 ((4 * u) ^ 3) ≤ 64 * min 1 (u ^ 3) := by
  have e : (4 * u) ^ 3 = 64 * u ^ 3 := by ring
  rw [e]
  have hx : 0 ≤ u ^ 3 := pow_nonneg hu 3
  rcases le_total (u ^ 3) 1 with h | h
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans (by linarith)
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (by linarith)

/-- **Class arithmetic** (step (4)): the contribution of one class, with the shell factor and the weight. -/
theorem mkt_class_arith (N q h r u τ z' R h' L4 D C₀ : ℝ) (hN : 0 < N) (hq : q = N⁻¹) (hh : 0 < h)
    (hr : 0 < r) (hu : 0 < u) (hτ : 0 ≤ τ) (hz : 0 < z') (hR : 0 < R) (hh' : 0 ≤ h') (hD : 0 ≤ D)
    (hL : 0 ≤ L4) (hC : 0 ≤ C₀) :
    2 * (q / z') * ((2 * q / (r * u)) * (C₀ * L4 * ((z' / R) ^ 2 *
      (N ^ 4 * (τ * R ^ 2) * (8 * h' * R ^ 2) * (h * (4 * r) ^ 2 * (4 * u) * min 1 ((4 * u) ^ 3)))) * D)) ≤
      131072 * (C₀ * L4 * D) * ((N * τ * z' * (N * h' * R ^ 2)) * (N * h * r ^ 2 * u * min 1 (u ^ 3)) *
        (q / (r * u))) := by
  have hmin := mkt_min_four u hu.le
  have e1 : (4 * u) * min 1 ((4 * u) ^ 3) ≤ 256 * u * min 1 (u ^ 3) := by
    have := mul_le_mul_of_nonneg_left hmin (by linarith : (0 : ℝ) ≤ 4 * u)
    have e : 4 * u * (64 * min 1 (u ^ 3)) = 256 * u * min 1 (u ^ 3) := by ring
    linarith
  have inner : C₀ * L4 * ((z' / R) ^ 2 * (N ^ 4 * (τ * R ^ 2) * (8 * h' * R ^ 2) *
      (h * (4 * r) ^ 2 * (4 * u) * min 1 ((4 * u) ^ 3)))) * D ≤
      C₀ * L4 * ((z' / R) ^ 2 * (N ^ 4 * (τ * R ^ 2) * (8 * h' * R ^ 2) *
      (h * (4 * r) ^ 2 * (256 * u * min 1 (u ^ 3))))) * D := by
    have e2 : h * (4 * r) ^ 2 * (4 * u) * min 1 ((4 * u) ^ 3) =
        (h * (4 * r) ^ 2) * ((4 * u) * min 1 ((4 * u) ^ 3)) := by ring
    have e3 : h * (4 * r) ^ 2 * (256 * u * min 1 (u ^ 3)) = (h * (4 * r) ^ 2) * (256 * u * min 1 (u ^ 3)) := by
      ring
    rw [e2, e3]
    have hc : 0 ≤ C₀ * L4 * (z' / R) ^ 2 * D * (N ^ 4 * (τ * R ^ 2) * (8 * h' * R ^ 2) * (h * (4 * r) ^ 2)) := by
      positivity
    have hA : (h * (4 * r) ^ 2) * ((4 * u) * min 1 ((4 * u) ^ 3)) ≤ (h * (4 * r) ^ 2) * (256 * u * min 1 (u ^ 3)) :=
      mul_le_mul_of_nonneg_left e1 (by positivity)
    have hB := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ C₀ * L4 * (z' / R) ^ 2 * D * (N ^ 4 * (τ * R ^ 2) * (8 * h' * R ^ 2)))
    linarith [hB]
  have hfin : 2 * (q / z') * ((2 * q / (r * u)) * (C₀ * L4 * ((z' / R) ^ 2 *
      (N ^ 4 * (τ * R ^ 2) * (8 * h' * R ^ 2) * (h * (4 * r) ^ 2 * (4 * u) * min 1 ((4 * u) ^ 3)))) * D)) ≤
      2 * (q / z') * ((2 * q / (r * u)) * (C₀ * L4 * ((z' / R) ^ 2 *
      (N ^ 4 * (τ * R ^ 2) * (8 * h' * R ^ 2) * (h * (4 * r) ^ 2 * (256 * u * min 1 (u ^ 3)))) ) * D)) := by
    have hq0 : 0 ≤ 2 * (q / z') := by
      rw [hq]; positivity
    have hq1 : 0 ≤ 2 * q / (r * u) := by
      rw [hq]; positivity
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left inner hq1) hq0
  refine hfin.trans (le_of_eq ?_)
  rw [hq]
  field_simp
  ring

end ChaosF.Proofs
