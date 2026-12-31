module

public import RieszChaos.ProofsB.ZeroSub.Zsp11Pre

/-!
# zsp_11: product-form bound for the weight `h` used in `zsp11_err`

With `p = G^(-1/64)`, `P = G^(-1/32)` and `c = A^(1/64)`, the weight
`((1{G<b}) + (1{G'<b}) + ε) p p'` is bounded by `(4c + c²) P P'`, for `G, G' ≤ A`, `b ≤ 2`,
`0 ≤ ε ≤ 1`. This makes the pair kernel of `D` integrable by the product lemmas.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace RieszChaos.ProofsB

theorem zsp11_hprod {G G' A b ε : ℝ} (hG : 0 < G) (hG' : 0 < G') (hGA : G ≤ A)
    (hG'A : G' ≤ A) (hb : 0 < b) (hb2 : b ≤ 2) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ((if G < b then (1 : ℝ) else 0) + (if G' < b then (1 : ℝ) else 0) + ε) *
        G ^ (-(1 / 64 : ℝ)) * G' ^ (-(1 / 64 : ℝ)) ≤
      (4 * A ^ (1 / 64 : ℝ) + A ^ (1 / 64 : ℝ) * A ^ (1 / 64 : ℝ)) *
        G ^ (-(1 / 32 : ℝ)) * G' ^ (-(1 / 32 : ℝ)) := by
  have hp0 : 0 ≤ G ^ (-(1 / 64 : ℝ)) := Real.rpow_nonneg hG.le _
  have hq0 : 0 ≤ G' ^ (-(1 / 64 : ℝ)) := Real.rpow_nonneg hG'.le _
  have hP0 : 0 ≤ G ^ (-(1 / 32 : ℝ)) := Real.rpow_nonneg hG.le _
  have hQ0 : 0 ≤ G' ^ (-(1 / 32 : ℝ)) := Real.rpow_nonneg hG'.le _
  have hc0 : 0 ≤ A ^ (1 / 64 : ℝ) := Real.rpow_nonneg (le_trans hG.le hGA) _
  have hb0 : 0 ≤ b ^ (1 / 64 : ℝ) := Real.rpow_nonneg hb.le _
  have hb2' : b ^ (1 / 64 : ℝ) ≤ 2 := by
    calc b ^ (1 / 64 : ℝ) ≤ (2 : ℝ) ^ (1 / 64 : ℝ) := Real.rpow_le_rpow hb.le hb2 (by norm_num)
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have f1 : G ^ (-(1 / 64 : ℝ)) ≤ A ^ (1 / 64 : ℝ) * G ^ (-(1 / 32 : ℝ)) :=
    zsp11_pw hG hGA
  have f2 : G' ^ (-(1 / 64 : ℝ)) ≤ A ^ (1 / 64 : ℝ) * G' ^ (-(1 / 32 : ℝ)) :=
    zsp11_pw hG' hG'A
  have pp : G ^ (-(1 / 64 : ℝ)) * G ^ (-(1 / 64 : ℝ)) = G ^ (-(1 / 32 : ℝ)) := by
    rw [← Real.rpow_add hG]; norm_num
  have qq : G' ^ (-(1 / 64 : ℝ)) * G' ^ (-(1 / 64 : ℝ)) = G' ^ (-(1 / 32 : ℝ)) := by
    rw [← Real.rpow_add hG']; norm_num
  have i1 := zsp11_ind_le (G := G) (b := b) hG hb
  have i2 := zsp11_ind_le (G := G') (b := b) hG' hb
  -- the three terms
  have t1 : (if G < b then (1 : ℝ) else 0) * G ^ (-(1 / 64 : ℝ)) * G' ^ (-(1 / 64 : ℝ)) ≤
      2 * A ^ (1 / 64 : ℝ) * G ^ (-(1 / 32 : ℝ)) * G' ^ (-(1 / 32 : ℝ)) := by
    calc (if G < b then (1 : ℝ) else 0) * G ^ (-(1 / 64 : ℝ)) * G' ^ (-(1 / 64 : ℝ))
        ≤ (b ^ (1 / 64 : ℝ) * G ^ (-(1 / 64 : ℝ))) * G ^ (-(1 / 64 : ℝ)) *
            G' ^ (-(1 / 64 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right i1 hp0) hq0
      _ = b ^ (1 / 64 : ℝ) * G ^ (-(1 / 32 : ℝ)) * G' ^ (-(1 / 64 : ℝ)) := by
          rw [← pp]; ring
      _ ≤ b ^ (1 / 64 : ℝ) * G ^ (-(1 / 32 : ℝ)) * (A ^ (1 / 64 : ℝ) * G' ^ (-(1 / 32 : ℝ))) :=
          mul_le_mul_of_nonneg_left f2 (mul_nonneg hb0 hP0)
      _ ≤ 2 * G ^ (-(1 / 32 : ℝ)) * (A ^ (1 / 64 : ℝ) * G' ^ (-(1 / 32 : ℝ))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb2' hP0)
            (mul_nonneg hc0 hQ0)
      _ = 2 * A ^ (1 / 64 : ℝ) * G ^ (-(1 / 32 : ℝ)) * G' ^ (-(1 / 32 : ℝ)) := by ring
  have t2 : (if G' < b then (1 : ℝ) else 0) * G ^ (-(1 / 64 : ℝ)) * G' ^ (-(1 / 64 : ℝ)) ≤
      2 * A ^ (1 / 64 : ℝ) * G ^ (-(1 / 32 : ℝ)) * G' ^ (-(1 / 32 : ℝ)) := by
    calc (if G' < b then (1 : ℝ) else 0) * G ^ (-(1 / 64 : ℝ)) * G' ^ (-(1 / 64 : ℝ))
        ≤ (b ^ (1 / 64 : ℝ) * G' ^ (-(1 / 64 : ℝ))) * G' ^ (-(1 / 64 : ℝ)) *
            G ^ (-(1 / 64 : ℝ)) :=
          by
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right i2 hq0) hp0
            linarith [this, mul_comm (G ^ (-(1 / 64 : ℝ))) (G' ^ (-(1 / 64 : ℝ)))]
      _ = b ^ (1 / 64 : ℝ) * G' ^ (-(1 / 32 : ℝ)) * G ^ (-(1 / 64 : ℝ)) := by
          rw [← qq]; ring
      _ ≤ b ^ (1 / 64 : ℝ) * G' ^ (-(1 / 32 : ℝ)) * (A ^ (1 / 64 : ℝ) * G ^ (-(1 / 32 : ℝ))) :=
          mul_le_mul_of_nonneg_left f1 (mul_nonneg hb0 hQ0)
      _ ≤ 2 * G' ^ (-(1 / 32 : ℝ)) * (A ^ (1 / 64 : ℝ) * G ^ (-(1 / 32 : ℝ))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb2' hQ0)
            (mul_nonneg hc0 hP0)
      _ = 2 * A ^ (1 / 64 : ℝ) * G ^ (-(1 / 32 : ℝ)) * G' ^ (-(1 / 32 : ℝ)) := by ring
  have t3 : ε * G ^ (-(1 / 64 : ℝ)) * G' ^ (-(1 / 64 : ℝ)) ≤
      A ^ (1 / 64 : ℝ) * A ^ (1 / 64 : ℝ) * G ^ (-(1 / 32 : ℝ)) * G' ^ (-(1 / 32 : ℝ)) := by
    have hpq : G ^ (-(1 / 64 : ℝ)) * G' ^ (-(1 / 64 : ℝ)) ≤
        (A ^ (1 / 64 : ℝ) * G ^ (-(1 / 32 : ℝ))) * (A ^ (1 / 64 : ℝ) * G' ^ (-(1 / 32 : ℝ))) :=
      mul_le_mul f1 f2 hq0 (mul_nonneg hc0 hP0)
    calc ε * G ^ (-(1 / 64 : ℝ)) * G' ^ (-(1 / 64 : ℝ))
        ≤ 1 * G ^ (-(1 / 64 : ℝ)) * G' ^ (-(1 / 64 : ℝ)) := by
          have := mul_nonneg hp0 hq0
          nlinarith [this]
      _ = G ^ (-(1 / 64 : ℝ)) * G' ^ (-(1 / 64 : ℝ)) := by ring
      _ ≤ _ := hpq
      _ = A ^ (1 / 64 : ℝ) * A ^ (1 / 64 : ℝ) * G ^ (-(1 / 32 : ℝ)) * G' ^ (-(1 / 32 : ℝ)) := by
          ring
  have hsplit : ((if G < b then (1 : ℝ) else 0) + (if G' < b then (1 : ℝ) else 0) + ε) *
        G ^ (-(1 / 64 : ℝ)) * G' ^ (-(1 / 64 : ℝ)) =
      (if G < b then (1 : ℝ) else 0) * G ^ (-(1 / 64 : ℝ)) * G' ^ (-(1 / 64 : ℝ)) +
      (if G' < b then (1 : ℝ) else 0) * G ^ (-(1 / 64 : ℝ)) * G' ^ (-(1 / 64 : ℝ)) +
      ε * G ^ (-(1 / 64 : ℝ)) * G' ^ (-(1 / 64 : ℝ)) := by ring
  have hrhs : (4 * A ^ (1 / 64 : ℝ) + A ^ (1 / 64 : ℝ) * A ^ (1 / 64 : ℝ)) *
        G ^ (-(1 / 32 : ℝ)) * G' ^ (-(1 / 32 : ℝ)) =
      2 * A ^ (1 / 64 : ℝ) * G ^ (-(1 / 32 : ℝ)) * G' ^ (-(1 / 32 : ℝ)) +
      2 * A ^ (1 / 64 : ℝ) * G ^ (-(1 / 32 : ℝ)) * G' ^ (-(1 / 32 : ℝ)) +
      A ^ (1 / 64 : ℝ) * A ^ (1 / 64 : ℝ) * G ^ (-(1 / 32 : ℝ)) * G' ^ (-(1 / 32 : ℝ)) := by
    ring
  rw [hsplit, hrhs]
  linarith [t1, t2, t3]

end RieszChaos.ProofsB
