module

public import RieszChaos.ProofsB.SoftReverse.SdyDefs

/-! # Elementary real estimates for the time integral of `sdyB` (prefix `sdk2_`) -/

@[expose] public section

open MeasureTheory Set
open RieszChaos RieszChaos.ProofsB.SoftUniform

namespace RieszChaos.ProofsB

/-- The envelope `E₂` in reciprocal form. -/
lemma sdk2_E2_eq (x : Pos) {d : ℝ} (hd : 0 < d) : sdyE 2 d x = 1 / (max ‖x‖ d) ^ 2 := by
  unfold sdyE
  rw [show (-(2:ℝ)) = -((2:ℕ):ℝ) by norm_num,
    Real.rpow_neg (le_trans hd.le (le_max_right _ _)), Real.rpow_natCast, one_div]

/-- Closest-approach estimate, case `δ ≤ 2x`: `min(1,δ) E₂ ≤ 2/d`. -/
lemma sdk2_H1 (δ x d : ℝ) (hd : 0 < d) (_hx : 0 ≤ x) (_hδ : 0 ≤ δ) (h : δ ≤ 2 * x) :
    min 1 δ * (1 / (max x d) ^ 2) ≤ 2 / d := by
  rcases le_total δ (2 * d) with h1 | h1
  · have hm : d ≤ max x d := le_max_right _ _
    have hm0 : 0 < max x d := lt_of_lt_of_le hd hm
    have hmin : min 1 δ ≤ 2 * d := (min_le_right _ _).trans h1
    have hq : 1 / (max x d) ^ 2 ≤ 1 / d ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hd.le hm 2)
    calc min 1 δ * (1 / (max x d) ^ 2) ≤ (2 * d) * (1 / d ^ 2) :=
          mul_le_mul hmin hq (by positivity) (by positivity)
      _ = 2 / d := by field_simp
  · have hδ0 : 0 < δ := by linarith
    have hm : δ / 2 ≤ max x d := by linarith [le_max_left x d]
    have hq : 1 / (max x d) ^ 2 ≤ 1 / (δ / 2) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hm 2)
    calc min 1 δ * (1 / (max x d) ^ 2) ≤ δ * (1 / (δ / 2) ^ 2) :=
          mul_le_mul (min_le_right _ _) hq (by positivity) hδ0.le
      _ = 4 / δ := by field_simp; ring
      _ ≤ 2 / d := by rw [div_le_div_iff₀ hδ0 hd]; linarith

/-- `min(1, C δ) ≤ C min(1, δ)` for `C ≥ 1`. -/
lemma sdk2_min_mul (C δ : ℝ) (hC : 1 ≤ C) (_hδ : 0 ≤ δ) :
    min 1 (C * δ) ≤ C * min 1 δ := by
  rcases le_total δ 1 with h | h
  · rw [min_eq_right h]
    exact min_le_right _ _
  · rw [min_eq_left h]
    linarith [min_le_left 1 (C * δ)]

/-- Half-line integral of `1/(b x + d)²`. -/
lemma sdk2_half {b d L : ℝ} (hb : 0 < b) (hd : 0 < d) (hL : 0 ≤ L) :
    ∫ x in (0:ℝ)..L, 1 / (b * x + d) ^ 2 ≤ 1 / (b * d) := by
  have key : ∀ x ∈ uIcc (0:ℝ) L,
      HasDerivAt (fun y : ℝ => -(b * (b * y + d))⁻¹) (1 / (b * x + d) ^ 2) x := by
    intro x hx
    rw [Set.uIcc_of_le hL] at hx
    have hx0 : 0 ≤ x := hx.1
    have hc : HasDerivAt (fun y : ℝ => b * (b * y + d)) (b * (b * 1)) x :=
      (((hasDerivAt_id' x).const_mul b).add_const d).const_mul b
    have hne : b * (b * x + d) ≠ 0 := by positivity
    have h2 := ((hc.inv hne).neg)
    convert h2 using 1
    field_simp
  have hint : IntervalIntegrable (fun x : ℝ => 1 / (b * x + d) ^ 2) volume 0 L := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro x hx
    rw [Set.uIcc_of_le hL] at hx
    have hpos : 0 < b * x + d := by nlinarith [mul_nonneg hb.le hx.1]
    exact pow_ne_zero 2 hpos.ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt key hint]
  have h1 : 0 ≤ (b * (b * L + d))⁻¹ := by positivity
  have h3 : 1 / (b * d) = (b * d)⁻¹ := one_div _
  show -(b * (b * L + d))⁻¹ - -(b * (b * 0 + d))⁻¹ ≤ 1 / (b * d)
  rw [mul_zero, zero_add, h3]
  linarith

/-- Tail integral of `1/(b |u-p| + d)²` over `[s,t] ∋ p`. -/
lemma sdk2_tail {b d s p t : ℝ} (hb : 0 < b) (hd : 0 < d) (hsp : s ≤ p) (hpt : p ≤ t) :
    ∫ u in s..t, 1 / (b * |u - p| + d) ^ 2 ≤ 2 / (b * d) := by
  have hpos : ∀ u : ℝ, 0 < b * |u - p| + d := fun u => by
    have := mul_nonneg hb.le (abs_nonneg (u - p)); linarith
  have hcont : Continuous (fun u : ℝ => 1 / (b * |u - p| + d) ^ 2) :=
    Continuous.div continuous_const (by fun_prop) (fun u => pow_ne_zero 2 (hpos u).ne')
  have hI1 : IntervalIntegrable (fun u : ℝ => 1 / (b * |u - p| + d) ^ 2) volume s p :=
    hcont.intervalIntegrable _ _
  have hI2 : IntervalIntegrable (fun u : ℝ => 1 / (b * |u - p| + d) ^ 2) volume p t :=
    hcont.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hI1 hI2]
  have h1 : ∫ u in s..p, 1 / (b * |u - p| + d) ^ 2 ≤ 1 / (b * d) := by
    have e1 : ∫ u in s..p, 1 / (b * |u - p| + d) ^ 2 =
        ∫ u in s..p, (fun x : ℝ => 1 / (b * x + d) ^ 2) (p - u) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le hsp] at hu
      have : |u - p| = p - u := by
        rw [abs_of_nonpos (by linarith [hu.2])]; ring
      simp only [this]
    rw [e1, intervalIntegral.integral_comp_sub_left (fun x : ℝ => 1 / (b * x + d) ^ 2) p, sub_self]
    exact sdk2_half hb hd (by linarith)
  have h2 : ∫ u in p..t, 1 / (b * |u - p| + d) ^ 2 ≤ 1 / (b * d) := by
    have e2 : ∫ u in p..t, 1 / (b * |u - p| + d) ^ 2 =
        ∫ u in p..t, (fun x : ℝ => 1 / (b * x + d) ^ 2) (u - p) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le hpt] at hu
      have : |u - p| = u - p := abs_of_nonneg (by linarith [hu.1])
      simp only [this]
    rw [e2, intervalIntegral.integral_comp_sub_right (fun x : ℝ => 1 / (b * x + d) ^ 2) p, sub_self]
    exact sdk2_half hb hd (by linarith)
  have h3 : 2 / (b * d) = 1 / (b * d) + 1 / (b * d) := by ring
  linarith

end RieszChaos.ProofsB
