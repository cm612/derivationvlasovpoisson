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

/-- Cubic part of the pointwise error: `(K/6) d³` is bounded by the monomials `x³`, `h² Q3`
(and `h³`, removed later by `h³ ≤ h²`). -/
lemma trkCK_err_T1 {K β C1 x J Q3 h d : ℝ} (hK : 0 ≤ K) (hβ : 0 ≤ β) (hC1 : 0 ≤ C1)
    (hx : 0 ≤ x) (hJ : 0 ≤ J) (h0 : 0 ≤ h) (hd0 : 0 ≤ d)
    (hdA : d ≤ (1 + β + C1) * (x + h + J)) (hJ3 : J ^ 3 ≤ h ^ 2 * Q3) :
    (K / 6) * d ^ 3 ≤ 8 / 3 * K * (1 + β + C1) ^ 3 * (x ^ 3 + h ^ 3 + h ^ 2 * Q3) := by
  have hA0 : 0 ≤ 1 + β + C1 := by linarith
  have h3 := pow_le_pow_left₀ hd0 hdA 3
  have h4 := trkCK_pow3_sum_le hx h0 hJ
  have h5 : (x + h + J) ^ 3 ≤ 16 * (x ^ 3 + h ^ 3 + h ^ 2 * Q3) := by linarith
  have h6 : ((1 + β + C1) * (x + h + J)) ^ 3 ≤
      (1 + β + C1) ^ 3 * (16 * (x ^ 3 + h ^ 3 + h ^ 2 * Q3)) := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left h5 (pow_nonneg hA0 3)
  have hK6 : 0 ≤ K / 6 := div_nonneg hK (by norm_num)
  have h7 := mul_le_mul_of_nonneg_left (h3.trans h6) hK6
  calc (K / 6) * d ^ 3 ≤ (K / 6) * ((1 + β + C1) ^ 3 * (16 * (x ^ 3 + h ^ 3 + h ^ 2 * Q3))) := h7
    _ = 8 / 3 * K * (1 + β + C1) ^ 3 * (x ^ 3 + h ^ 3 + h ^ 2 * Q3) := by ring

/-- Remaining part of the pointwise error: the kick term `K r`, the cross term `K p r` and the
quadratic term `(K/2) r²`, bounded by the monomials `x³`, `h x²`, `Q2`, `J`, `h²`. -/
lemma trkCK_err_T2345 {K β C1 x J Q2 h r p : ℝ} (hK : 0 ≤ K) (hβ : 0 ≤ β) (hC1 : 0 ≤ C1)
    (hx : 0 ≤ x) (hJ : 0 ≤ J) (hQ2 : 0 ≤ Q2) (h0 : 0 ≤ h) (h1 : h ≤ 1) (hr0 : 0 ≤ r)
    (hr : r ≤ C1 * (h ^ 2 + J)) (hp : p ≤ x + h * β) (hJ2 : J ^ 2 ≤ h * Q2)
    (hxJ : x * J ≤ (h * x ^ 2 + Q2) / 2) :
    K * r + K * p * r + (K / 2) * r ^ 2 ≤
      (K * C1 + K * C1 * β) * J + (K * C1 / 2) * (h * x ^ 2)
        + (K * C1 / 2 + K * C1 ^ 2) * Q2 + (K * C1 / 3) * x ^ 3
        + (2 / 3 * K * C1 + K * C1 * β + K * C1 + K * C1 ^ 2) * h ^ 2 := by
  have hh2 : h ^ 2 ≤ h := by
    have := mul_le_mul_of_nonneg_left h1 h0
    linarith
  have hh2le : h ^ 2 ≤ 1 := by linarith
  have hh3 : h ^ 3 ≤ h ^ 2 := by
    have := mul_le_mul_of_nonneg_left h1 (sq_nonneg h)
    linarith
  have h4 : h ^ 4 ≤ h ^ 2 := by
    have := mul_le_mul_of_nonneg_left hh2le (sq_nonneg h)
    linarith
  have hQh : h * Q2 ≤ Q2 := by
    have := mul_le_mul_of_nonneg_right h1 hQ2
    linarith
  have hJh : h * J ≤ J := by
    have := mul_le_mul_of_nonneg_right h1 hJ
    linarith
  -- kick term
  have T2 : K * r ≤ K * C1 * (h ^ 2 + J) := by
    have := mul_le_mul_of_nonneg_left hr hK
    linarith
  -- cross term
  have Tpr : K * p * r ≤ K * C1 * (x * h ^ 2 + x * J + β * h ^ 3 + β * h * J) := by
    have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp hr0) hK
    have h6 := mul_le_mul_of_nonneg_left hr (add_nonneg hx (mul_nonneg h0 hβ))
    have h7 := mul_le_mul_of_nonneg_left h6 hK
    linarith
  have inner : x * h ^ 2 + x * J + β * h ^ 3 + β * h * J ≤
      (x ^ 3 + 2 * h ^ 3) / 3 + (h * x ^ 2 + Q2) / 2 + β * h ^ 3 + β * J := by
    have Y1 : x * h ^ 2 ≤ (x ^ 3 + 2 * h ^ 3) / 3 := trkCK_young_xh2 hx h0
    have Y2 : β * h * J ≤ β * J := by
      have := mul_le_mul_of_nonneg_left hJh hβ
      linarith
    linarith [hxJ, Y1, Y2]
  have T4 : K * C1 * (x * h ^ 2 + x * J + β * h ^ 3 + β * h * J) ≤
      K * C1 * ((x ^ 3 + 2 * h ^ 3) / 3 + (h * x ^ 2 + Q2) / 2 + β * h ^ 3 + β * J) :=
    mul_le_mul_of_nonneg_left inner (mul_nonneg hK hC1)
  have coef0 : 0 ≤ 2 / 3 * K * C1 + K * C1 * β :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK) hC1) (mul_nonneg (mul_nonneg hK hC1) hβ)
  have H3 : (2 / 3 * K * C1 + K * C1 * β) * h ^ 3 ≤ (2 / 3 * K * C1 + K * C1 * β) * h ^ 2 :=
    mul_le_mul_of_nonneg_left hh3 coef0
  -- quadratic term
  have T5 : (K / 2) * r ^ 2 ≤ K * C1 ^ 2 * (h ^ 2 + Q2) := by
    have hr2 : r ^ 2 ≤ (C1 * (h ^ 2 + J)) ^ 2 := pow_le_pow_left₀ hr0 hr 2
    have hq : (h ^ 2 + J) ^ 2 ≤ 2 * (h ^ 4 + J ^ 2) := by
      nlinarith [sq_nonneg (h ^ 2 - J)]
    have hq2 : (C1 * (h ^ 2 + J)) ^ 2 ≤ C1 ^ 2 * (2 * (h ^ 4 + J ^ 2)) := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left hq (sq_nonneg C1)
    have hA : (K / 2) * r ^ 2 ≤ K * C1 ^ 2 * (h ^ 4 + J ^ 2) := by
      have := mul_le_mul_of_nonneg_left (hr2.trans hq2) (div_nonneg hK (by norm_num : (0:ℝ) ≤ 2))
      linarith
    have hkc : 0 ≤ K * C1 ^ 2 := mul_nonneg hK (sq_nonneg C1)
    have hB : K * C1 ^ 2 * (h ^ 4 + J ^ 2) ≤ K * C1 ^ 2 * (h ^ 2 + Q2) := by
      apply mul_le_mul_of_nonneg_left _ hkc
      linarith
    linarith
  linarith [T2, Tpr, T4, H3, T5]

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
  have hA0 : 0 ≤ 1 + β + C1 := by linarith
  have hh2 : h ^ 2 ≤ h := by
    have := mul_le_mul_of_nonneg_left h1 h0
    linarith
  have hh3 : h ^ 3 ≤ h ^ 2 := by
    have := mul_le_mul_of_nonneg_left h1 (sq_nonneg h)
    linarith
  have hdA : d ≤ (1 + β + C1) * (x + h + J) := by
    have hr' : C1 * (h ^ 2 + J) ≤ C1 * (x + h + J) :=
      mul_le_mul_of_nonneg_left (by linarith) hC1
    have hhJ : β * h ≤ β * (x + h + J) := by
      linarith [mul_nonneg hβ hx, mul_nonneg hβ hJ]
    have e : (1 + β + C1) * (x + h + J) = (x + h + J) + β * (x + h + J) + C1 * (x + h + J) := by
      ring
    linarith
  have T1 := trkCK_err_T1 hK hβ hC1 hx hJ h0 hd0 hdA hJ3
  have T2345 := trkCK_err_T2345 hK hβ hC1 hx hJ hQ2 h0 h1 hr0 hr hp hJ2 hxJ
  have hcoef : 0 ≤ 8 / 3 * K * (1 + β + C1) ^ 3 :=
    mul_nonneg (mul_nonneg (by norm_num) hK) (pow_nonneg hA0 3)
  have H4 : 8 / 3 * K * (1 + β + C1) ^ 3 * h ^ 3 ≤ 8 / 3 * K * (1 + β + C1) ^ 3 * h ^ 2 :=
    mul_le_mul_of_nonneg_left hh3 hcoef
  linarith [T1, T2345, H4]

end VPFPChaos.Tracking.Core
