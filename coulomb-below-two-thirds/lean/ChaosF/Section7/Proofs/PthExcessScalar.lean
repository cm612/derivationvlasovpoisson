module

public import ChaosF.Section7.Proofs.PthExcessTerms

/-! # Coefficients in the marker displacement bounds -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7

noncomputable def pth_excess_A (N : ℕ) (Cf Λ : ℝ) :=
  2000000 * logScale N + 2000 * (1 + Λ)^2 + 64 * Cf * (1 + Real.exp (max 1 Cf))

theorem pth_excess_scalar {N : ℕ} (hN : 2 ≤ N) (Cf Λ : ℝ) (hc : 0 ≤ Cf) (hl : 0 ≤ Λ)
    (H R x y z r p d : ℝ) (hh : 0 ≤ H) (hr : 0 ≤ R) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hb : 0 ≤ r) (hp : 0 ≤ p) (hd : 0 ≤ d) :
    9 * H * (Λ * x) + 4 * H * (192 * r + 192 * (x + y) * Λ + 4 * Λ^2 * z) +
        2000000 * logScale N * (R * p) + 64 * H^3 * Cf * (1 + Real.exp (max 1 Cf)) * d ≤
      pth_excess_A N Cf Λ * (H * (x + y + z + r) + R * p + H^3 * d) := by
  have hl' := zero_le_one.trans (st_logScale_one hN)
  let A := pth_excess_A N Cf Λ
  have hA : 2000 * (1 + Λ)^2 ≤ A := by
    unfold A pth_excess_A
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (by positivity)
  have ha : 2000000 * logScale N ≤ A := by
    unfold A pth_excess_A
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hc' : 64 * Cf * (1 + Real.exp (max 1 Cf)) ≤ A := by
    unfold A pth_excess_A
    exact le_add_of_nonneg_left (by positivity)
  calc
    _ = H * (777*Λ*x + 768*Λ*y + 16*Λ^2*z + 768*r) + 2000000 * logScale N * (R*p) +
        64 * Cf * (1 + Real.exp (max 1 Cf)) * (H^3*d) := by ring
    _ ≤ H * (A*x + A*y + A*z + A*r) + A * (R*p) + A * (H^3*d) := by
      have h1 : 777 * Λ ≤ A := by nlinarith
      have h2 : 768 * Λ ≤ A := by nlinarith
      have h3 : 16 * Λ^2 ≤ A := by nlinarith
      have h4 : 768 ≤ A := by nlinarith
      gcongr
    _ = _ := by unfold A; ring

end ChaosF.Proofs
