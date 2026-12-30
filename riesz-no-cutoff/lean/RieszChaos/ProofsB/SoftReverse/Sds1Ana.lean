module

public import RieszChaos.ProofsB.M2TruncatedL2Reduction

/-! # Elementary estimates for the dyadic assembly (prefix `sds1_`) -/

@[expose] public section

open MeasureTheory Set

namespace RieszChaos.ProofsB

/-- `d^{3/2} = d √d`. -/
lemma sds1_rpow32 {d : ℝ} (hd : 0 < d) : d ^ (3 / 2 : ℝ) = d * Real.sqrt d := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hd, Real.rpow_one,
    Real.sqrt_eq_rpow]

/-- The minimum appearing in the increment bound, rewritten with `1/d`. -/
lemma sds1_min_id {d Δ : ℝ} (hd : 0 < d) :
    min (Real.sqrt Δ / d) (Δ / d ^ (3 / 2 : ℝ))
      = (1 / d) * min (Real.sqrt Δ) (Δ / Real.sqrt d) := by
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 hd
  have e1 : Real.sqrt Δ / d = (1 / d) * Real.sqrt Δ := by ring
  have e2 : Δ / d ^ (3 / 2 : ℝ) = (1 / d) * (Δ / Real.sqrt d) := by
    rw [sds1_rpow32 hd]
    field_simp
  rw [e1, e2, mul_min_of_nonneg _ _ (one_div_nonneg.2 hd.le)]

/-- The power `d^a / d = d^{a-1}`, applied to the two exponents of the bound. -/
lemma sds1_Mn_div {N d : ℝ} (hN : 0 ≤ N) (hd : 0 < d) :
    (N ^ (-(1 : ℝ) / 2) * d ^ (-(1 : ℝ) / 2) + N⁻¹ * d ^ (-(2 : ℝ))) / d
      = N ^ (-(1 : ℝ) / 2) * d ^ (-(3 : ℝ) / 2) + N⁻¹ * d ^ (-(3 : ℝ)) := by
  have h1 : d ^ (-(3 : ℝ) / 2) = d ^ (-(1 : ℝ) / 2) / d := by
    rw [← Real.rpow_sub_one hd.ne']; norm_num
  have h2 : d ^ (-(3 : ℝ)) = d ^ (-(2 : ℝ)) / d := by
    rw [← Real.rpow_sub_one hd.ne']; norm_num
  rw [h1, h2]
  ring

/-- `√L (1 + |log(L/d)|) ≤ (C₀ + 1)(1 + log(1/d))` for `0 ≤ L ≤ 1` and `0 < d ≤ 1`. -/
lemma sds1_log_bound {C₀ d L : ℝ} (hC₀ : 0 ≤ C₀) (hd : 0 < d) (hd1 : d ≤ 1)
    (hL0 : 0 ≤ L) (hL1 : L ≤ 1)
    (hC : Real.sqrt L * (1 + |Real.log L|) ≤ C₀) :
    Real.sqrt L * (1 + |Real.log (L / d)|) ≤ (C₀ + 1) * (1 + Real.log (1 / d)) := by
  have hℓ : 0 ≤ Real.log (1 / d) := Real.log_nonneg ((one_le_one_div hd hd1))
  rcases hL0.eq_or_lt with h0 | hLpos
  · subst h0
    simp only [Real.sqrt_zero, zero_mul]
    have : 0 ≤ C₀ + 1 := by linarith
    exact mul_nonneg this (by linarith)
  · have hlog : Real.log (L / d) = Real.log L + Real.log (1 / d) := by
      rw [Real.log_div hLpos.ne' hd.ne', one_div, Real.log_inv]
      ring
    have habs : |Real.log (L / d)| ≤ |Real.log L| + Real.log (1 / d) := by
      rw [hlog]
      exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hℓ])
    have hs1 : Real.sqrt L ≤ 1 := Real.sqrt_le_one.2 hL1
    have hsq0 : 0 ≤ Real.sqrt L := Real.sqrt_nonneg L
    calc Real.sqrt L * (1 + |Real.log (L / d)|)
        ≤ Real.sqrt L * (1 + (|Real.log L| + Real.log (1 / d))) :=
          mul_le_mul_of_nonneg_left (by linarith) hsq0
      _ = Real.sqrt L * (1 + |Real.log L|) + Real.sqrt L * Real.log (1 / d) := by ring
      _ ≤ C₀ + Real.log (1 / d) := by
          have := mul_le_mul_of_nonneg_right hs1 hℓ
          linarith
      _ ≤ (C₀ + 1) * (1 + Real.log (1 / d)) := by nlinarith

end RieszChaos.ProofsB
