module

public import ChaosF.Section9.Proofs.LongParams
public import ChaosF.Section7.Proofs.PthScales

/-! # Part F, Section 9: smallness of the signed far error and field evaluation cost (L10020–10082) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc)
open S9 (Pm xT xb xe lp_absorb)
open Set

private lemma lngB_signed_rate {N : ℕ} (hn : (1 : ℝ) ≤ N) :
    sc xb N + Real.sqrt (likelihoodScale N * charge N / sc xb N) +
      likelihoodScale N * charge N / sc xb N ^ 2 ≤ 3 * sc (-110785 * eta) N := by
  have hpos : (0 : ℝ) < N := zero_lt_one.trans_le hn
  have hb : sc xb N ≤ sc (-110785 * eta) N :=
    Real.rpow_le_rpow_of_exponent_le hn (by norm_num [xb, eta])
  have hsqrt : Real.sqrt (likelihoodScale N * charge N / sc xb N) ≤ sc (-110785 * eta) N := by
    unfold likelihoodScale charge sc
    rw [← Real.rpow_neg_one, ← Real.rpow_add hpos, ← Real.rpow_sub hpos,
      Real.sqrt_eq_rpow, ← Real.rpow_mul hpos.le]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [xb, eta])
  have hq : likelihoodScale N * charge N / sc xb N ^ 2 ≤ sc (-110785 * eta) N := by
    unfold likelihoodScale charge sc
    rw [← Real.rpow_neg_one, ← Real.rpow_add hpos, ← Real.rpow_mul_natCast hpos.le, ← Real.rpow_sub hpos]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [xb, eta])
  linarith

theorem lngB_force_scale (P : Pm) (hPC : 0 < P.C) (Cf : ℝ) (hCf : 0 < Cf) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ u ∈ Icc 0 (2 * sc xT N),
      P.Lc N * (u + (N : ℝ) ^ (-10 : ℝ)) *
        (sc xb N + Real.sqrt (likelihoodScale N * charge N / sc xb N) +
          likelihoodScale N * charge N / sc xb N ^ 2) ≤ sc xe N / 8 ∧
      u * (Cf * u) ≤ 1 / 8 := by
  let e := xT - 110785 * eta
  let θ := xe - e
  have hθ : 0 < θ := by norm_num [θ, e, xe, xT, eta]
  obtain ⟨N₁, h₁⟩ := pth_log_small (36 * P.C) θ P.mc hθ
  obtain ⟨N₂, h₂⟩ := lp_absorb (32 * Cf) (-(2 * xT)) (by norm_num [xT, eta])
  refine ⟨max N₁ N₂, ?_⟩
  intro N hlarge hN u hu
  have hn2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hn1 : (1 : ℝ) ≤ N := by linarith
  have hn : (0 : ℝ) < N := by linarith
  have ht : 0 < sc xT N := Real.rpow_pos_of_pos hn _
  have he : 0 < sc e N := Real.rpow_pos_of_pos hn _
  have hθN : 0 < sc θ N := Real.rpow_pos_of_pos hn _
  have hL : 0 ≤ logScale N := by
    change 0 ≤ Real.log (2 * (N : ℝ))
    exact Real.log_nonneg (by linarith)
  have hLc : 0 ≤ P.Lc N := mul_nonneg hPC.le (pow_nonneg hL _)
  have htail : (N : ℝ) ^ (-10 : ℝ) ≤ sc xT N :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [xT, eta])
  have htime : u + (N : ℝ) ^ (-10 : ℝ) ≤ 3 * sc xT N := by linarith [hu.2]
  have htime0 : 0 ≤ u + (N : ℝ) ^ (-10 : ℝ) := add_nonneg hu.1 (Real.rpow_nonneg hn.le _)
  have hcost : 36 * P.C * logScale N ^ P.mc ≤ 1 / 2 * sc θ N :=
    (div_le_iff₀ hθN).1 (h₁ N (le_max_left _ _ |>.trans hlarge))
  have hcombine : sc θ N * sc e N = sc xe N := by
    unfold sc
    rw [← Real.rpow_add hn]
    congr 1
    dsimp only [θ]
    ring
  constructor
  · calc
      _ ≤ P.Lc N * (3 * sc xT N) * (3 * sc (-110785 * eta) N) :=
        (mul_le_mul_of_nonneg_left (lngB_signed_rate hn1) (mul_nonneg hLc htime0)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htime hLc)
            (mul_nonneg (by norm_num) (Real.rpow_nonneg hn.le _)))
      _ = (36 * P.C * logScale N ^ P.mc) * sc e N / 4 := by
        have hprod : sc e N = sc xT N * sc (-110785 * eta) N := by
          unfold sc
          rw [← Real.rpow_add hn]
          congr 1
          dsimp only [e]
          ring
        rw [hprod]
        unfold Pm.Lc
        ring
      _ ≤ (1 / 2 * sc θ N) * sc e N / 4 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcost he.le) (by norm_num)
      _ = sc xe N / 8 := by rw [mul_assoc, hcombine]; ring
  · have habsorb : (32 * Cf) ≤ sc (-(2 * xT)) N := h₂ N (le_max_right _ _ |>.trans hlarge)
    have hpow : sc (-(2 * xT)) N * (sc xT N) ^ 2 = 1 := by
      unfold sc
      rw [← Real.rpow_mul_natCast hn.le, ← Real.rpow_add hn, show -(2 * xT) + xT * (2 : ℕ) = 0 by push_cast; ring,
        Real.rpow_zero]
    calc
      u * (Cf * u) = Cf * u ^ 2 := by ring
      _ ≤ Cf * (2 * sc xT N) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.1 hu.2 2) hCf.le
      _ = ((32 * Cf) * (sc xT N) ^ 2) / 8 := by ring
      _ ≤ (sc (-(2 * xT)) N * (sc xT N) ^ 2) / 8 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right habsorb (sq_nonneg _)) (by norm_num)
      _ = 1 / 8 := by rw [hpow]

#print axioms lngB_force_scale

end ChaosF.Proofs
