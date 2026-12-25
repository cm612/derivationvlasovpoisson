module

public import ChaosF.Section4.Proofs.PartitionLengths
public import ChaosF.Section3.Scales

/-! # The power gain after summing the regular-pair allowance -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc eUm eU ehs lStar eP)

noncomputable def omi_regular_price (N : ℕ) (β : ℝ) : ℝ :=
  let q := charge N / coreRadius β N
  let s := Real.sqrt q
  q + s * scH N + s * q * (1/sc eUm N + scH N/sc ehs N) + q * (1+scH N/sc ehs N)

theorem omi_regular_gain {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : BetaRange β) :
    (1/scH N + 1/hc' N) * omi_regular_price N β ≤ 12 * powScale (-60) N := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn₀ : (0 : ℝ) < N := zero_lt_one.trans_le hn
  let q := charge N / coreRadius β N
  let s := Real.sqrt q
  let Q := powScale (-261000) N
  let S := powScale (-130500) N
  have hq₀ : 0 ≤ q := by unfold q charge coreRadius; positivity
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hQ₀ : 0 ≤ Q := Real.rpow_nonneg hn₀.le _
  have hq : q ≤ Q := by
    unfold q Q charge coreRadius powScale
    rw [← Real.rpow_neg_one, ← Real.rpow_sub hn₀]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta]; linarith [hβ.2])
  have hs : s ≤ S := by
    unfold s q S charge coreRadius powScale
    rw [← Real.rpow_neg_one, ← Real.rpow_sub hn₀, Real.sqrt_eq_rpow, ← Real.rpow_mul hn₀.le]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta]; linarith [hβ.2])
  have hH₀ : 0 < scH N := powScale_pos _ (by omega)
  have hhs₀ : 0 < sc ehs N := Real.rpow_pos_of_pos hn₀ _
  have hUm₀ : 0 < sc eUm N := Real.rpow_pos_of_pos hn₀ _
  have hratio : scH N / sc ehs N ≤ 1 := by
    apply (div_le_iff₀ hhs₀).mpr
    rw [one_mul]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [scH, powScale, ehs, eta])
  have hsUm : s ≤ sc eUm N := hs.trans (Real.rpow_le_rpow_of_exponent_le hn
    (by norm_num [S, powScale, eUm, eU, lStar, eP, eta]))
  have hs₁ : s ≤ 1 := hs.trans (Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num [S, powScale, eta]))
  have hsmall : s * scH N ≤ Q := by
    apply (mul_le_mul_of_nonneg_right hs hH₀.le).trans
    unfold S Q scH powScale
    rw [← Real.rpow_add hn₀]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
  have hfirst : s * (1/sc eUm N + scH N/sc ehs N) ≤ 2 := by
    rw [mul_add, mul_one_div]
    have hx : s / sc eUm N ≤ 1 := (div_le_iff₀ hUm₀).mpr (by simpa only [one_mul] using hsUm)
    have hy : s * (scH N / sc ehs N) ≤ s := mul_le_of_le_one_right hs₀ hratio
    linarith only [hx, hy, hs₁]
  have hthird : s*q*(1/sc eUm N + scH N/sc ehs N) ≤ 2*Q := by
    calc
      _ = q * (s * (1/sc eUm N + scH N/sc ehs N)) := by ring
      _ ≤ q * 2 := mul_le_mul_of_nonneg_left hfirst hq₀
      _ ≤ _ := by linarith only [hq]
  have hfourth : q*(1+scH N/sc ehs N) ≤ 2*Q := by
    calc
      _ ≤ q * 2 := mul_le_mul_of_nonneg_left (by linarith only [hratio]) hq₀
      _ ≤ _ := by linarith only [hq]
  have hprice : omi_regular_price N β ≤ 6 * Q := by
    change q + s * scH N + s*q*(1/sc eUm N + scH N/sc ehs N) + q*(1+scH N/sc ehs N) ≤ _
    linarith only [hq, hsmall, hthird, hfourth]
  have hhc : hc' N = powScale (-260940) N := by
    unfold hc' scD powScale
    rw [← Real.rpow_mul hn₀.le, ← Real.rpow_add hn₀]
    congr 1
    norm_num [eta]
  have hhc₀ : 0 < hc' N := hhc ▸ powScale_pos _ (by omega)
  have hhcH : hc' N ≤ scH N := by
    rw [hhc]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [scH, powScale, eta])
  have hsum : 1/scH N + 1/hc' N ≤ 2/hc' N := by
    rw [show 2/hc' N = 1/hc' N + 1/hc' N by ring]
    exact add_le_add (div_le_div_of_nonneg_left (by norm_num) hhc₀ hhcH) le_rfl
  have hsum₀ : 0 ≤ 1/scH N + 1/hc' N := by positivity
  calc
    _ ≤ (1/scH N + 1/hc' N) * (6*Q) := mul_le_mul_of_nonneg_left hprice hsum₀
    _ ≤ (2/hc' N) * (6*Q) := mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = 12 * (Q/hc' N) := by ring
    _ = _ := by
      rw [hhc]
      unfold Q powScale
      rw [← Real.rpow_sub hn₀]
      congr 2
      norm_num [eta]

end ChaosF.Proofs
