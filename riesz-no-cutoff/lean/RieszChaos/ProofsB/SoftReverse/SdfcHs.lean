module

public import RieszChaos.ProofsB.SoftReverse.SdfcSetup

/-! # C1: the Hilbert-Schmidt norm of `A_t` (prefix `sdfc_`)

`sdfc_hs`: `∫ (A_t)² = 4ℓβ_t + O(ε(1+tℓ))` and `∫ (A_t)² ≤ C₅ t ℓ` eventually in `N`. -/

@[expose] public section
set_option autoImplicit false

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter Topology
open RieszChaos RieszChaos.Proofs

/-- `(y⁴)^{1/4} = y` for `y ≥ 0`. -/
lemma sdfc_rpow4 {y : ℝ} (hy : 0 ≤ y) : (y ^ 4 : ℝ) ^ ((1 : ℝ) / 4) = y := by
  rw [show ((1 : ℝ) / 4) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
  exact Real.pow_rpow_inv_natCast hy (by norm_num)

lemma sdfc_tlog_aux (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    s * s * (1 + 2 * s⁻¹) ≤ 3 * s := by
  have hsi : s * s * (2 * s⁻¹) = 2 * s := by field_simp
  have : s * s * (1 + 2 * s⁻¹) = s * s + 2 * s := by
    rw [mul_add, mul_one, hsi]
  rw [this]
  nlinarith

/-- `t (1 + |log t|) ≤ 3 √t` on `(0,1]`. -/
lemma sdfc_tlog {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    t * (1 + |Real.log t|) ≤ 3 * Real.sqrt t := by
  have hs0 : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have hss : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
  have hs1 : Real.sqrt t ≤ 1 := by nlinarith
  have hlt : Real.log t = 2 * Real.log (Real.sqrt t) := by
    rw [Real.log_sqrt ht0.le]; ring
  have hlog_nonpos : Real.log t ≤ 0 := Real.log_nonpos ht0.le ht1
  have hinv : Real.log (Real.sqrt t)⁻¹ ≤ (Real.sqrt t)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr hs0)
  rw [Real.log_inv] at hinv
  have habs : |Real.log t| ≤ 2 * (Real.sqrt t)⁻¹ := by
    rw [abs_of_nonpos hlog_nonpos, hlt]
    have : 0 ≤ (Real.sqrt t)⁻¹ := (inv_pos.mpr hs0).le
    linarith
  calc t * (1 + |Real.log t|) ≤ t * (1 + 2 * (Real.sqrt t)⁻¹) :=
        mul_le_mul_of_nonneg_left (by linarith) ht0.le
    _ = Real.sqrt t * Real.sqrt t * (1 + 2 * (Real.sqrt t)⁻¹) := by rw [hss]
    _ ≤ 3 * Real.sqrt t := sdfc_tlog_aux _ hs0 hs1

/-- The `ε`-bound for `|A²-4ℓβ|`, pure real algebra. -/
lemma sdfc_core {ε G K' w Kb C₂ t ℓ R Q J B : ℝ} (hε : 0 < ε) (hG : 0 ≤ G) (hK' : 0 ≤ K')
    (hw : 0 ≤ w) (hC₂ : 0 ≤ C₂) (hKb : 0 ≤ Kb) (ht0 : 0 < t) (ht1 : t ≤ 1) (hℓ1 : 1 ≤ ℓ)
    (hJ0 : 0 ≤ J) (hJb : J ≤ 1 + C₂ * t * (1 + ℓ))
    (hR : |R - Q| ≤ G * (K' * t ^ 3 + w * t ^ 2 * J + t ^ 4))
    (hQ : |Q - B| ≤ 3 * Kb * Real.sqrt t)
    (hw' : G * w * (1 + C₂) ≤ ε / 16)
    (hℓa : 8 * (G * K') ≤ ε * ℓ) (hℓb : 8 * G ≤ ε * ℓ) (hq : 12 * Kb ≤ ε * Real.sqrt ℓ) :
    |R - B| ≤ ε * (1 + t * ℓ) := by
  have hs : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  have hsl : 0 ≤ Real.sqrt ℓ := Real.sqrt_nonneg ℓ
  have htl : 0 ≤ t * ℓ := by positivity
  have hx : (Real.sqrt t * Real.sqrt ℓ) ^ 2 = t * ℓ := by
    rw [mul_pow, Real.sq_sqrt ht0.le, Real.sq_sqrt (by linarith)]
  have hGw : G * w ≤ ε / 16 := by
    have h1 : G * w ≤ G * w * (1 + C₂) := by
      have : 0 ≤ G * w := mul_nonneg hG hw
      nlinarith
    linarith
  have hGwC : G * w * C₂ ≤ ε / 16 := by
    have h1 : G * w * C₂ ≤ G * w * (1 + C₂) := by
      have : 0 ≤ G * w := mul_nonneg hG hw
      nlinarith
    linarith
  -- the logarithmic term
  have hd : 3 * Kb * Real.sqrt t ≤ ε / 8 * (1 + t * ℓ) := by
    have h2 : 2 * (Real.sqrt t * Real.sqrt ℓ) ≤ 1 + t * ℓ := by
      nlinarith [sq_nonneg (Real.sqrt t * Real.sqrt ℓ - 1)]
    have h3 : 3 * Kb ≤ ε / 4 * Real.sqrt ℓ := by linarith
    have h4 : 3 * Kb * Real.sqrt t ≤ ε / 4 * Real.sqrt ℓ * Real.sqrt t :=
      mul_le_mul_of_nonneg_right h3 hs
    have h5 : ε / 4 * Real.sqrt ℓ * Real.sqrt t = ε / 8 * (2 * (Real.sqrt t * Real.sqrt ℓ)) := by
      ring
    have h6 : ε / 8 * (2 * (Real.sqrt t * Real.sqrt ℓ)) ≤ ε / 8 * (1 + t * ℓ) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    linarith
  -- the three polynomial pieces
  have ht3 : t ^ 3 ≤ t := by nlinarith
  have ht2 : t ^ 2 ≤ t := by nlinarith
  have ht4 : t ^ 4 ≤ t := by nlinarith
  have hpa : G * K' * t ^ 3 ≤ ε / 8 * (t * ℓ) := by
    have h1 : G * K' * t ^ 3 ≤ G * K' * t :=
      mul_le_mul_of_nonneg_left ht3 (mul_nonneg hG hK')
    have h2 : G * K' * t ≤ ε * ℓ / 8 * t :=
      mul_le_mul_of_nonneg_right (by linarith) ht0.le
    nlinarith
  have hpc : G * t ^ 4 ≤ ε / 8 * (t * ℓ) := by
    have h1 : G * t ^ 4 ≤ G * t := mul_le_mul_of_nonneg_left ht4 hG
    have h2 : G * t ≤ ε * ℓ / 8 * t := mul_le_mul_of_nonneg_right (by linarith) ht0.le
    nlinarith
  have hpb : G * w * t ^ 2 * J ≤ 3 * ε / 16 * (t * ℓ) := by
    have h1 : G * w * t ^ 2 * J ≤ G * w * t ^ 2 * (1 + C₂ * t * (1 + ℓ)) :=
      mul_le_mul_of_nonneg_left hJb (mul_nonneg (mul_nonneg hG hw) (sq_nonneg t))
    have h2 : G * w * t ^ 2 * (1 + C₂ * t * (1 + ℓ)) =
        G * w * t ^ 2 + G * w * C₂ * t ^ 3 * (1 + ℓ) := by ring
    have h3 : G * w * t ^ 2 ≤ ε / 16 * t := by
      have : G * w * t ^ 2 ≤ G * w * t :=
        mul_le_mul_of_nonneg_left ht2 (mul_nonneg hG hw)
      have h' : G * w * t ≤ ε / 16 * t := mul_le_mul_of_nonneg_right hGw ht0.le
      linarith
    have h4 : G * w * C₂ * t ^ 3 * (1 + ℓ) ≤ ε / 16 * (t * (2 * ℓ)) := by
      have ht3' : t ^ 3 ≤ t := ht3
      have hA : G * w * C₂ * t ^ 3 ≤ ε / 16 * t := by
        have h7 : G * w * C₂ * t ^ 3 ≤ ε / 16 * t ^ 3 :=
          mul_le_mul_of_nonneg_right hGwC (pow_nonneg ht0.le 3)
        have h8 : ε / 16 * t ^ 3 ≤ ε / 16 * t := mul_le_mul_of_nonneg_left ht3' (by linarith)
        linarith
      have h9 : 1 + ℓ ≤ 2 * ℓ := by linarith
      have h10 : G * w * C₂ * t ^ 3 * (1 + ℓ) ≤ ε / 16 * t * (2 * ℓ) := by
        apply mul_le_mul hA h9 (by linarith) (by nlinarith)
      nlinarith
    have hl : t ≤ t * ℓ := by nlinarith
    nlinarith
  have hsum : |R - Q| + |Q - B| ≤ ε * (1 + t * ℓ) := by
    have hpieces : G * (K' * t ^ 3 + w * t ^ 2 * J + t ^ 4) =
        G * K' * t ^ 3 + G * w * t ^ 2 * J + G * t ^ 4 := by ring
    rw [hpieces] at hR
    nlinarith
  calc |R - B| ≤ |R - Q| + |Q - B| := abs_sub_le _ _ _
    _ ≤ ε * (1 + t * ℓ) := hsum

/-- Second clause: the crude bound `∫A² ≤ C₅ t ℓ`. -/
lemma sdfc_second {G K' w C₂ C₄ t ℓ R Q J : ℝ} (hG : 0 ≤ G) (hK' : 0 ≤ K') (hw : 0 ≤ w)
    (hwC : w ≤ C₄) (hC₄ : 0 ≤ C₄) (hC₂ : 0 ≤ C₂) (ht0 : 0 < t) (ht1 : t ≤ 1) (hℓ1 : 1 ≤ ℓ)
    (hJ0 : 0 ≤ J) (hJb : J ≤ 1 + C₂ * t * (1 + ℓ)) (hQ : Q ≤ C₂ * t * (1 + ℓ))
    (hR : |R - Q| ≤ G * (K' * t ^ 3 + w * t ^ 2 * J + t ^ 4)) :
    R ≤ (2 * C₂ + G * (K' + C₄ * (1 + 2 * C₂) + 1)) * t * ℓ := by
  have htl : 0 ≤ t * ℓ := by positivity
  have hQ2 : Q ≤ 2 * C₂ * (t * ℓ) := by
    have : C₂ * t * (1 + ℓ) ≤ C₂ * t * (2 * ℓ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  have hpieces : G * (K' * t ^ 3 + w * t ^ 2 * J + t ^ 4) ≤
      G * (K' * (t * ℓ) + C₄ * (1 + 2 * C₂) * (t * ℓ) + (t * ℓ)) := by
    apply mul_le_mul_of_nonneg_left _ hG
    have a1 : K' * t ^ 3 ≤ K' * (t * ℓ) := by
      apply mul_le_mul_of_nonneg_left _ hK'
      nlinarith
    have a2 : w * t ^ 2 * J ≤ C₄ * (1 + 2 * C₂) * (t * ℓ) := by
      have b1 : w * t ^ 2 * J ≤ C₄ * t ^ 2 * (1 + C₂ * t * (1 + ℓ)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hwC (sq_nonneg t)) hJb hJ0
        exact mul_nonneg hC₄ (sq_nonneg t)
      have b2 : C₄ * t ^ 2 * (1 + C₂ * t * (1 + ℓ)) ≤ C₄ * (1 + 2 * C₂) * (t * ℓ) := by
        have c1 : t ^ 2 ≤ t * ℓ := by nlinarith
        have c2 : t ^ 2 * (C₂ * t * (1 + ℓ)) ≤ 2 * C₂ * (t * ℓ) := by
          have : t ^ 2 * (C₂ * t * (1 + ℓ)) = C₂ * t ^ 3 * (1 + ℓ) := by ring
          rw [this]
          have d1 : t ^ 3 ≤ t := by nlinarith
          have d2 : C₂ * t ^ 3 * (1 + ℓ) ≤ C₂ * t * (2 * ℓ) := by
            have e0 : C₂ * t ^ 3 ≤ C₂ * t := mul_le_mul_of_nonneg_left d1 hC₂
            have e1 : C₂ * t ^ 3 * (1 + ℓ) ≤ C₂ * t * (1 + ℓ) :=
              mul_le_mul_of_nonneg_right e0 (by linarith)
            have e2 : C₂ * t * (1 + ℓ) ≤ C₂ * t * (2 * ℓ) :=
              mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC₂ ht0.le)
            linarith
          have d3 : C₂ * t * (2 * ℓ) = 2 * C₂ * (t * ℓ) := by ring
          linarith
        nlinarith
      linarith
    have a3 : t ^ 4 ≤ t * ℓ := by
      have h3 : t ^ 3 ≤ 1 := pow_le_one₀ ht0.le ht1
      have h4 : t ^ 4 ≤ t := by
        have : t ^ 4 = t * t ^ 3 := by ring
        rw [this]
        nlinarith
      exact h4.trans (le_mul_of_one_le_right ht0.le hℓ1)
    nlinarith
  have hfin : R ≤ Q + G * (K' * (t * ℓ) + C₄ * (1 + 2 * C₂) * (t * ℓ) + (t * ℓ)) := by
    have := (abs_le.mp hR).2
    linarith
  nlinarith

end RieszChaos.ProofsB
