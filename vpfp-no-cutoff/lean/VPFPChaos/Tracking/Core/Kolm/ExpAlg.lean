module

public import VPFPChaos.Tracking.Core.Kolm.TaylorGen

/-!
# Real-number majorant for the pointwise Taylor error

Pure algebra.  For nonnegative reals `x` (the endpoint noise norm), `J` and `Q2`, `Q3`
(the time integrals of the noise norm and of its second and third powers), `h ∈ [0,1]`, and the
kick data `p`, `r`, `d`, the second-order Taylor error `(K/6) d³ + K r + K p r + (K/2) r²` is
bounded by an explicit linear combination of the monomials `x³`, `h x²`, `Q2`, `h² Q3`, `J`, `h²`.
This is the pointwise input to the expectation estimate of the generator expansion.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core

/-- `(p + q)³ ≤ 4 (p³ + q³)` for nonnegative `p, q`. -/
lemma trkCK_pow3_add_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (p + q) ^ 3 ≤ 4 * (p ^ 3 + q ^ 3) := by
  nlinarith [mul_nonneg (add_nonneg hp hq) (sq_nonneg (p - q))]

/-- `(x + h + J)³ ≤ 16 (x³ + h³ + J³)` for nonnegative arguments. -/
lemma trkCK_pow3_sum_le {x h J : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) (hJ : 0 ≤ J) :
    (x + h + J) ^ 3 ≤ 16 * (x ^ 3 + h ^ 3 + J ^ 3) := by
  have h1 := trkCK_pow3_add_le (add_nonneg hx hh) hJ
  have h2 := trkCK_pow3_add_le hx hh
  have h3 := pow_nonneg hJ 3
  nlinarith [h1, h2, h3]

/-- Young-type bound `x h² ≤ (x³ + 2 h³)/3` for nonnegative `x, h`. -/
lemma trkCK_young_xh2 {x h : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) :
    x * h ^ 2 ≤ (x ^ 3 + 2 * h ^ 3) / 3 := by
  nlinarith [mul_nonneg (sq_nonneg (x - h)) (by linarith : (0:ℝ) ≤ x + 2 * h)]

set_option maxHeartbeats 1200000 in
/-- The pointwise Taylor error bounded by the monomial majorant. -/
theorem trkCK_err_maj {K β C1 x J Q2 Q3 h d p r : ℝ} (hK : 0 ≤ K) (hβ : 0 ≤ β)
    (hC1 : 0 ≤ C1) (hx : 0 ≤ x) (hJ : 0 ≤ J) (hQ2 : 0 ≤ Q2) (hQ3 : 0 ≤ Q3) (h0 : 0 ≤ h)
    (h1 : h ≤ 1) (hd0 : 0 ≤ d) (hp0 : 0 ≤ p) (hr0 : 0 ≤ r) (hd : d ≤ x + h * β + r)
    (hp : p ≤ x + h * β) (hr : r ≤ C1 * (h ^ 2 + J)) (hJ2 : J ^ 2 ≤ h * Q2)
    (hJ3 : J ^ 3 ≤ h ^ 2 * Q3) (hxJ : x * J ≤ (h * x ^ 2 + Q2) / 2) :
    (K / 6) * d ^ 3 + K * r + K * p * r + (K / 2) * r ^ 2 ≤
      (8 / 3 * K * (1 + β + C1) ^ 3 + K * C1 / 3) * x ^ 3 + (K * C1 / 2) * (h * x ^ 2)
        + (K * C1 / 2 + K * C1 ^ 2) * Q2 + (8 / 3 * K * (1 + β + C1) ^ 3) * (h ^ 2 * Q3)
        + (K * C1 + K * C1 * β) * J
        + (8 / 3 * K * (1 + β + C1) ^ 3 + 2 / 3 * K * C1 + K * C1 * β + K * C1
            + K * C1 ^ 2) * h ^ 2 := by
  set A := 1 + β + C1 with hA
  have hA0 : 0 ≤ A := by rw [hA]; linarith
  -- the total displacement is dominated by `A (x + h + J)`
  have hhJ : h * β ≤ β * (x + h + J) := by
    nlinarith [mul_nonneg hβ hx, mul_nonneg hβ hJ]
  have hh2 : h ^ 2 ≤ h := by
    have := mul_le_mul_of_nonneg_left h1 h0
    nlinarith [this]
  have hrC : C1 * (h ^ 2 + J) ≤ C1 * (x + h + J) :=
    mul_le_mul_of_nonneg_left (by linarith) hC1
  have hdA : d ≤ A * (x + h + J) := by
    have e : A * (x + h + J) = (x + h + J) + β * (x + h + J) + C1 * (x + h + J) := by
      rw [hA]; ring
    linarith
  have hd3 : d ^ 3 ≤ A ^ 3 * (16 * (x ^ 3 + h ^ 3 + J ^ 3)) := by
    have h3 := pow_le_pow_left₀ hd0 hdA 3
    have h4 := trkCK_pow3_sum_le hx h0 hJ
    calc d ^ 3 ≤ (A * (x + h + J)) ^ 3 := h3
      _ = A ^ 3 * (x + h + J) ^ 3 := by ring
      _ ≤ A ^ 3 * (16 * (x ^ 3 + h ^ 3 + J ^ 3)) :=
          mul_le_mul_of_nonneg_left h4 (pow_nonneg hA0 3)
  have hK6 : 0 ≤ K / 6 := div_nonneg hK (by norm_num)
  have T1 : (K / 6) * d ^ 3 ≤ 8 / 3 * K * A ^ 3 * (x ^ 3 + h ^ 3 + h ^ 2 * Q3) := by
    have hJ3' : J ^ 3 ≤ h ^ 2 * Q3 := hJ3
    have := mul_le_mul_of_nonneg_left hd3 hK6
    have hA3 : 0 ≤ 8 / 3 * K * A ^ 3 :=
      mul_nonneg (mul_nonneg (by norm_num) hK) (pow_nonneg hA0 3)
    have h5 : A ^ 3 * (16 * (x ^ 3 + h ^ 3 + J ^ 3)) ≤ A ^ 3 * (16 * (x ^ 3 + h ^ 3 + h ^ 2 * Q3)) :=
      mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hA0 3)
    nlinarith [h5, this, hA3]
  have hh3 : h ^ 3 ≤ h ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg h) (sub_nonneg.2 h1)]
  have hcoef : 0 ≤ 8 / 3 * K * (1 + β + C1) ^ 3 + 2 / 3 * K * C1 + K * C1 * β :=
    add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK) (pow_nonneg hA0 3))
      (mul_nonneg (mul_nonneg (by norm_num) hK) hC1)) (mul_nonneg (mul_nonneg hK hC1) hβ)
  have H3 : (8 / 3 * K * A ^ 3 + 2 / 3 * K * C1 + K * C1 * β) * h ^ 3 ≤
      (8 / 3 * K * A ^ 3 + 2 / 3 * K * C1 + K * C1 * β) * h ^ 2 :=
    mul_le_mul_of_nonneg_left hh3 hcoef
  have hh4 : h ^ 4 ≤ h ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg h) (sub_nonneg.2 h1), mul_nonneg (pow_nonneg h0 2) (pow_nonneg h0 2)]
  have T2 : K * r ≤ K * C1 * (h ^ 2 + J) := by
    have := mul_le_mul_of_nonneg_left hr hK
    nlinarith [this]
  have hpr : K * p * r ≤ K * (x + h * β) * r := by
    have := mul_le_mul_of_nonneg_right hp hr0
    nlinarith [mul_le_mul_of_nonneg_left this hK]
  have T3 : K * (x + h * β) * r ≤ K * C1 * (x * h ^ 2 + x * J + β * h ^ 3 + β * h * J) := by
    have hrr : (x + h * β) * r ≤ (x + h * β) * (C1 * (h ^ 2 + J)) :=
      mul_le_mul_of_nonneg_left hr (add_nonneg hx (mul_nonneg h0 hβ))
    have := mul_le_mul_of_nonneg_left hrr hK
    nlinarith [this]
  have Y1 : x * h ^ 2 ≤ (x ^ 3 + 2 * h ^ 3) / 3 := trkCK_young_xh2 hx h0
  have Y2 : β * h * J ≤ β * J := by
    have := mul_le_mul_of_nonneg_right h1 hJ
    nlinarith [mul_le_mul_of_nonneg_left (show h * J ≤ J by linarith) hβ]
  have T4 : K * C1 * (x * h ^ 2 + x * J + β * h ^ 3 + β * h * J) ≤
      K * C1 * ((x ^ 3 + 2 * h ^ 3) / 3 + (h * x ^ 2 + Q2) / 2 + β * h ^ 3 + β * J) := by
    have := mul_le_mul_of_nonneg_left (by linarith [Y1, Y2, hxJ] :
      x * h ^ 2 + x * J + β * h ^ 3 + β * h * J ≤
        (x ^ 3 + 2 * h ^ 3) / 3 + (h * x ^ 2 + Q2) / 2 + β * h ^ 3 + β * J)
      (mul_nonneg hK hC1)
    exact this
  have T5 : (K / 2) * r ^ 2 ≤ K * C1 ^ 2 * (h ^ 4 + h * Q2) := by
    have hr2 : r ^ 2 ≤ (C1 * (h ^ 2 + J)) ^ 2 := pow_le_pow_left₀ hr0 hr 2
    have hq : (h ^ 2 + J) ^ 2 ≤ 2 * (h ^ 4 + J ^ 2) := by
      nlinarith [sq_nonneg (h ^ 2 - J)]
    have hq2 : (C1 * (h ^ 2 + J)) ^ 2 ≤ C1 ^ 2 * (2 * (h ^ 4 + J ^ 2)) := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left hq (by positivity)
    have := mul_le_mul_of_nonneg_left (le_trans hr2 hq2) (div_nonneg hK (by norm_num : (0:ℝ) ≤ 2))
    have hJ2' : K * C1 ^ 2 * J ^ 2 ≤ K * C1 ^ 2 * (h * Q2) :=
      mul_le_mul_of_nonneg_left hJ2 (mul_nonneg hK (sq_nonneg C1))
    linarith [this, hJ2']
  have hh4Q : h * Q2 ≤ Q2 := by
    have := mul_le_mul_of_nonneg_right h1 hQ2
    linarith
  have hQ : K * C1 ^ 2 * (h ^ 4 + h * Q2) ≤ K * C1 ^ 2 * (h ^ 2 + Q2) := by
    have : h ^ 4 + h * Q2 ≤ h ^ 2 + Q2 := by linarith
    exact mul_le_mul_of_nonneg_left this (mul_nonneg hK (sq_nonneg C1))
  linarith [T1, T2, hpr, T3, T4, T5, hQ, H3]

end VPFPChaos.Tracking.Core
