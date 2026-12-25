module

public import ChaosF.Section7.Proofs.PthShortGain
public import ChaosF.Section7.Proofs.PthShortPoint
public import ChaosF.Section7.Proofs.PthShortColumnScale

/-! # Absorbing the visit costs in the uniform restart bounds -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

variable {N : ℕ} (L : Restart N)

theorem pth_short_cost_const (hN : 2 ≤ N) (F : Pred) (A Cf C₁ : ℝ) (m : ℕ)
    (hA : 0 ≤ A) (hP : 0 ≤ L.I.P) (hh : 0 < L.I.h) (hΛ : 0 ≤ C₁ * logScale N ^ m)
    (C : Finset Pos) (hc : (C.card : ℝ) ≤ (3 + 2 * |Cf|) * (C₁ * logScale N ^ m * L.I.P))
    (hg : (16 * A * (3 + 2 * |Cf|) * |C₁|^3) * logScale N ^ (1 + m*3) * L.I.P *
      (N * L.I.h^3 * scTau N * scRho N) ≤ tiny L (1/100)) :
    A * (8 * logScale N) * (2 * (C.card : ℝ) * (C₁ * logScale N ^ m)^2 *
      (sStar2 F.E N + N * L.I.h^3 * scTau N * scRho N)) ≤
    ((1 + 16 * A * (3 + 2 * |Cf|) * |C₁|^3) * logScale N ^ (1 + m*3)) *
      (L.I.P * sStar2 F.E N) + tiny L (1/100) := by
  have hl := zero_le_one.trans (st_logScale_one hN)
  have hs : 0 ≤ sStar2 F.E N := by unfold sStar2 charge Env.ε coreRadius; positivity
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hρ : 0 ≤ scRho N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have he : |C₁| * logScale N ^ m = C₁ * logScale N ^ m := by
    calc
      _ = |C₁ * logScale N ^ m| := by rw [abs_mul, abs_of_nonneg (pow_nonneg hl m)]
      _ = _ := abs_of_nonneg hΛ
  let X := N * L.I.h^3 * scTau N * scRho N
  let D := 16 * A * (3 + 2 * |Cf|) * |C₁|^3
  have hx : 0 ≤ X := by unfold X; positivity
  calc
    _ ≤ A * (8 * logScale N) * (2 * ((3 + 2 * |Cf|) * (C₁ * logScale N ^ m * L.I.P)) *
        (C₁ * logScale N ^ m)^2 * (sStar2 F.E N + X)) := by gcongr
    _ = (D * logScale N ^ (1 + m*3)) * (L.I.P * sStar2 F.E N) +
        D * logScale N ^ (1 + m*3) * L.I.P * X := by
      unfold D
      rw [pow_add, pow_one, pow_mul, ← he]
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity))
      (mul_nonneg hP hs)) hg

theorem pth_short_sum_const (Cf C₁ : ℝ) (m : ℕ) (z : ℝ)
    (hg : (512 * 72 * (2 + |Cf|) * C₁^2) * logScale N ^ (1 + m*2) * L.I.P *
      (scTau N * charge N * L.I.h^2 * (charge N / z^2 / L.I.h^3 + 2*N*scTau N / L.I.h)) ≤
        tiny L (1/100)) :
    8 * scTau N * (L.I.h * ((64 * charge N * pth_short_B L (C₁ * logScale N ^ m) z) *
      ((2 + |Cf|) * L.I.h * (C₁ * logScale N ^ m * L.I.P)))) ≤ tiny L (1/100) := by
  refine le_trans (le_of_eq ?_) hg
  unfold pth_short_B
  rw [pow_add, pow_one, pow_mul]
  ring

end ChaosF.Proofs
