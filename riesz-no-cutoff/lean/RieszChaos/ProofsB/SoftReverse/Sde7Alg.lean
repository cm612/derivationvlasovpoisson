module

public import RieszChaos.ProofsB.SoftReverse.Sde7Mk

/-! # M6f: real algebra for the final L² constant (prefix `sde7_`) -/

@[expose] public section

namespace RieszChaos.ProofsB

/-- Combination of the five term bounds into `K · S² · (G+q)²`, with `S = XY + X²Y⁴`. -/
lemma sde7_alg (C C5 K₁ K₂ G q X Y ta tb tc td te : ℝ)
    (hC : 0 ≤ C) (hC5 : 0 ≤ C5) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hG : 0 ≤ G) (hq : 0 ≤ q)
    (hX0 : 0 ≤ X) (hX1 : X ^ 2 ≤ 1) (hY1 : 1 ≤ Y)
    (ha : ta ≤ 6 * X ^ 2 * (C ^ 2 * G ^ 2 * (C5 * Y ^ 2)))
    (hb : tb ≤ 160 * K₁ * X ^ 4 * q ^ 2)
    (hc : tc ≤ (13 * C * G * ((1 + C5) * (X * Y) + C5 * (X ^ 2 * Y ^ 4))) ^ 2)
    (hd : td ≤ K₂ * X ^ 4 * Y ^ 2 * q ^ 2)
    (he : te ≤ 324 * X ^ 2 * C ^ 4 * G ^ 2) :
    ta + tb + tc + td + te
      ≤ (6 * C ^ 2 * C5 + 160 * K₁ + (13 * C * (1 + C5)) ^ 2 + 324 * C ^ 4 + K₂)
          * (X * Y + X ^ 2 * Y ^ 4) ^ 2 * (G + q) ^ 2 := by
  have hY0 : 0 ≤ Y := zero_le_one.trans hY1
  have hY2 : 1 ≤ Y ^ 2 := by nlinarith
  set U := X * Y with hUdef
  set V := X ^ 2 * Y ^ 4 with hVdef
  have hU0 : 0 ≤ U := mul_nonneg hX0 hY0
  have hV0 : 0 ≤ V := mul_nonneg (sq_nonneg X) (pow_nonneg hY0 4)
  have hUS : U ≤ U + V := by linarith
  have hVS : V ≤ U + V := by linarith
  have hXY2 : X ^ 2 * Y ^ 2 ≤ (U + V) ^ 2 := by
    have : X ^ 2 * Y ^ 2 = U ^ 2 := by rw [hUdef]; ring
    rw [this]
    exact pow_le_pow_left₀ hU0 hUS 2
  have hX2sq : 0 ≤ X ^ 2 := sq_nonneg X
  have hX4 : X ^ 4 ≤ (U + V) ^ 2 := by
    calc X ^ 4 = X ^ 2 * X ^ 2 := by ring
      _ ≤ X ^ 2 * Y ^ 2 := mul_le_mul_of_nonneg_left (by linarith) hX2sq
      _ ≤ (U + V) ^ 2 := hXY2
  have hX2 : X ^ 2 ≤ (U + V) ^ 2 := by
    calc X ^ 2 = X ^ 2 * 1 := by ring
      _ ≤ X ^ 2 * Y ^ 2 := mul_le_mul_of_nonneg_left hY2 hX2sq
      _ ≤ (U + V) ^ 2 := hXY2
  have hX4Y2 : X ^ 4 * Y ^ 2 ≤ (U + V) ^ 2 := by
    calc X ^ 4 * Y ^ 2 = X ^ 2 * (X ^ 2 * Y ^ 2) := by ring
      _ ≤ 1 * (X ^ 2 * Y ^ 2) := mul_le_mul_of_nonneg_right hX1 (mul_nonneg hX2sq (sq_nonneg Y))
      _ ≤ (U + V) ^ 2 := by linarith [hXY2]
  have hW : 0 ≤ (U + V) ^ 2 := sq_nonneg _
  -- individual bounds
  have hA : ta ≤ (6 * C ^ 2 * C5 * G ^ 2) * (U + V) ^ 2 := by
    have e1 : 6 * X ^ 2 * (C ^ 2 * G ^ 2 * (C5 * Y ^ 2)) = (6 * C ^ 2 * C5 * G ^ 2) * (X ^ 2 * Y ^ 2) := by ring
    have hcoef : 0 ≤ 6 * C ^ 2 * C5 * G ^ 2 := by positivity
    calc ta ≤ 6 * X ^ 2 * (C ^ 2 * G ^ 2 * (C5 * Y ^ 2)) := ha
      _ = (6 * C ^ 2 * C5 * G ^ 2) * (X ^ 2 * Y ^ 2) := e1
      _ ≤ (6 * C ^ 2 * C5 * G ^ 2) * (U + V) ^ 2 := mul_le_mul_of_nonneg_left hXY2 hcoef
  have hB : tb ≤ (160 * K₁ * q ^ 2) * (U + V) ^ 2 := by
    have hcoef : 0 ≤ 160 * K₁ * q ^ 2 := by positivity
    calc tb ≤ 160 * K₁ * X ^ 4 * q ^ 2 := hb
      _ = (160 * K₁ * q ^ 2) * X ^ 4 := by ring
      _ ≤ (160 * K₁ * q ^ 2) * (U + V) ^ 2 := mul_le_mul_of_nonneg_left hX4 hcoef
  have hin : 13 * C * G * ((1 + C5) * U + C5 * V) ≤ 13 * C * G * (1 + C5) * (U + V) := by
    have hdiff : 13 * C * G * (1 + C5) * (U + V) - 13 * C * G * ((1 + C5) * U + C5 * V)
        = 13 * C * G * V := by ring
    have : 0 ≤ 13 * C * G * V := mul_nonneg (by positivity) hV0
    linarith
  have hin0 : 0 ≤ 13 * C * G * ((1 + C5) * U + C5 * V) := by
    refine mul_nonneg (by positivity) ?_
    exact add_nonneg (mul_nonneg (by linarith) hU0) (mul_nonneg hC5 hV0)
  have hC' : tc ≤ ((13 * C * (1 + C5)) ^ 2 * G ^ 2) * (U + V) ^ 2 := by
    calc tc ≤ (13 * C * G * ((1 + C5) * U + C5 * V)) ^ 2 := hc
      _ ≤ (13 * C * G * (1 + C5) * (U + V)) ^ 2 := pow_le_pow_left₀ hin0 hin 2
      _ = ((13 * C * (1 + C5)) ^ 2 * G ^ 2) * (U + V) ^ 2 := by ring
  have hD' : td ≤ (K₂ * q ^ 2) * (U + V) ^ 2 := by
    have hcoef : 0 ≤ K₂ * q ^ 2 := by positivity
    calc td ≤ K₂ * X ^ 4 * Y ^ 2 * q ^ 2 := hd
      _ = (K₂ * q ^ 2) * (X ^ 4 * Y ^ 2) := by ring
      _ ≤ (K₂ * q ^ 2) * (U + V) ^ 2 := mul_le_mul_of_nonneg_left hX4Y2 hcoef
  have hE' : te ≤ (324 * C ^ 4 * G ^ 2) * (U + V) ^ 2 := by
    have hcoef : 0 ≤ 324 * C ^ 4 * G ^ 2 := by positivity
    calc te ≤ 324 * X ^ 2 * C ^ 4 * G ^ 2 := he
      _ = (324 * C ^ 4 * G ^ 2) * X ^ 2 := by ring
      _ ≤ (324 * C ^ 4 * G ^ 2) * (U + V) ^ 2 := mul_le_mul_of_nonneg_left hX2 hcoef
  have hsum : ta + tb + tc + td + te ≤ (6 * C ^ 2 * C5 * G ^ 2 + 160 * K₁ * q ^ 2
      + (13 * C * (1 + C5)) ^ 2 * G ^ 2 + K₂ * q ^ 2 + 324 * C ^ 4 * G ^ 2) * (U + V) ^ 2 := by
    nlinarith [hA, hB, hC', hD', hE']
  have hGq : G ^ 2 ≤ (G + q) ^ 2 := by nlinarith
  have hqq : q ^ 2 ≤ (G + q) ^ 2 := by nlinarith
  have hK : 6 * C ^ 2 * C5 * G ^ 2 + 160 * K₁ * q ^ 2 + (13 * C * (1 + C5)) ^ 2 * G ^ 2
      + K₂ * q ^ 2 + 324 * C ^ 4 * G ^ 2
      ≤ (6 * C ^ 2 * C5 + 160 * K₁ + (13 * C * (1 + C5)) ^ 2 + 324 * C ^ 4 + K₂) * (G + q) ^ 2 := by
    have h1 : 0 ≤ 6 * C ^ 2 * C5 := by positivity
    have h2 : 0 ≤ 160 * K₁ := by positivity
    have h3 : 0 ≤ (13 * C * (1 + C5)) ^ 2 := by positivity
    have h4 : 0 ≤ 324 * C ^ 4 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hGq h1, mul_le_mul_of_nonneg_left hqq h2,
      mul_le_mul_of_nonneg_left hGq h3, mul_le_mul_of_nonneg_left hqq hK₂,
      mul_le_mul_of_nonneg_left hGq h4]
  calc ta + tb + tc + td + te
      ≤ (6 * C ^ 2 * C5 * G ^ 2 + 160 * K₁ * q ^ 2
          + (13 * C * (1 + C5)) ^ 2 * G ^ 2 + K₂ * q ^ 2 + 324 * C ^ 4 * G ^ 2) * (U + V) ^ 2 := hsum
    _ ≤ ((6 * C ^ 2 * C5 + 160 * K₁ + (13 * C * (1 + C5)) ^ 2 + 324 * C ^ 4 + K₂) * (G + q) ^ 2)
          * (U + V) ^ 2 := mul_le_mul_of_nonneg_right hK hW
    _ = _ := by ring

end RieszChaos.ProofsB
