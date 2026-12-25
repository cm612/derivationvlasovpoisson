module

public import ChaosF.Section3.Scales

/-! # A single price for the ordinary and exceptional regular components -/

@[expose] public section
namespace ChaosF.Proofs
open S3

theorem omi_regular_scalar {P q s h u v B δ M x y A C D R W : ℝ}
    (hp : 0 ≤ P) (hq : 0 ≤ q) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hh : 0 ≤ h) (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : 0 ≤ B) (hd : 0 ≤ δ)
    (hm : 1 ≤ M) (hx : 0 ≤ x) (hx' : x ≤ M * P) (hy : 0 ≤ y) (hy' : y ≤ M * P)
    (ha : 0 ≤ A) (ha' : A ≤ M*h) (hc : 0 ≤ C) (hc' : C ≤ M)
    (ht : 0 ≤ D) (ht' : D ≤ M) (hr : 0 ≤ R) (hr' : R ≤ M)
    (hw : 0 ≤ W) (hw' : W ≤ M) :
    C * (2*x*q + s*(x*A+B)) +
    (D * (2*y*q + s*(y*A + (y*(R*q*u)+δ) + B)) + (y*(W*q*v)+δ)) ≤
    4 * M^3 * (P * (q + s*h + s*q*u + q*v) + (B+δ)) := by
  have h0 := zero_le_one.trans hm
  have h₁ : M ≤ M^2 := by nlinarith
  have h₂ : M^2 ≤ M^3 := by nlinarith [mul_le_mul_of_nonneg_right hm (sq_nonneg M)]
  have h₃ : s*(B+δ) ≤ B+δ := mul_le_of_le_one_left (by positivity) hs'
  have h₄ : s*B ≤ B := mul_le_of_le_one_left hb hs'
  calc
    _ ≤ M * (2*(M*P)*q + s*((M*P)*(M*h)+B)) +
        (M * (2*(M*P)*q + s*((M*P)*(M*h) + ((M*P)*(M*q*u)+δ) + B)) +
          ((M*P)*(M*q*v)+δ)) := by gcongr
    _ = 4*M^2*(P*q) + 2*M^3*(P*s*h) + M^3*(P*s*q*u) + M^2*(P*q*v)
          + M*(s*B) + M*(s*(B+δ)) + δ := by ring
    _ ≤ 4*M^3*(P*q) + 2*M^3*(P*s*h) + M^3*(P*s*q*u) + M^3*(P*q*v)
          + M^3*B + M^3*(B+δ) + M^3*δ := by
      have h₅ : δ ≤ M^3*δ := le_mul_of_one_le_left hd (one_le_pow₀ hm)
      have h₆ := h₁.trans h₂
      gcongr
    _ ≤ _ := by
      linarith only [mul_nonneg (pow_nonneg h0 3) (show 0 ≤ 2*(P*s*h) + 3*(P*s*q*u)
        + 3*(P*q*v) + 2*(B+δ) by positivity)]

end ChaosF.Proofs
