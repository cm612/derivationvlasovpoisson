module

public import ChaosF.Section7.Proofs.PthShortGain
public import ChaosF.Section7.Proofs.PthThirdColumn
public import ChaosF.Section7.Proofs.PthShortColumnScale

/-! # Absorbing the visit costs in the uniform restart bounds -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

variable {N : ℕ} (L : Restart N)

theorem pth_third_cost_const (hN : 2 ≤ N) (F : Pred) (A Cf C₁ : ℝ) (m : ℕ)
    (hA : 0 ≤ A) (hP : 0 ≤ L.I.P) (hh : 0 < L.I.h) (hΛ : 0 ≤ C₁ * logScale N ^ m)
    (C : Finset Pos) (hc : (C.card : ℝ) ≤ (3 + 2 * |Cf|) * (C₁ * logScale N ^ m * L.I.P))
    (hg : (128 * A * (3 + 2 * |Cf|) * |C₁|^2) * logScale N ^ (2 + m*2) * L.I.P *
      (N * L.I.h^3 * scTau N * scRho N * powScale 20000 N) ≤ tiny L (1/100)) :
    A * (8 * logScale N) * (2 * (C.card : ℝ) * (8 * logScale N) * (C₁ * logScale N ^ m) *
      (sStar2 F.E N + N * L.I.h^3 * scTau N * scRho N * powScale 20000 N)) ≤
    ((1 + 128 * A * (3 + 2 * |Cf|) * |C₁|^2) * logScale N ^ (2 + m*2)) *
      (L.I.P * sStar2 F.E N) + tiny L (1/100) := by
  have hl := zero_le_one.trans (st_logScale_one hN)
  have hs : 0 ≤ sStar2 F.E N := by unfold sStar2 charge Env.ε coreRadius; positivity
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hρ : 0 ≤ scRho N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have he : |C₁| * logScale N ^ m = C₁ * logScale N ^ m := by
    calc
      _ = |C₁ * logScale N ^ m| := by rw [abs_mul, abs_of_nonneg (pow_nonneg hl m)]
      _ = _ := abs_of_nonneg hΛ
  let X := N * L.I.h^3 * scTau N * scRho N * powScale 20000 N
  let D := 128 * A * (3 + 2 * |Cf|) * |C₁|^2
  have hg₀ : 0 ≤ powScale 20000 N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hx : 0 ≤ X := by unfold X; positivity
  calc
    _ ≤ A * (8 * logScale N) * (2 * ((3 + 2 * |Cf|) * (C₁ * logScale N ^ m * L.I.P)) *
        (8 * logScale N) * (C₁ * logScale N ^ m) * (sStar2 F.E N + X)) := by gcongr
    _ = (D * logScale N ^ (2 + m*2)) * (L.I.P * sStar2 F.E N) +
        D * logScale N ^ (2 + m*2) * L.I.P * X := by
      unfold D
      rw [pow_add, pow_mul, ← he]
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity))
      (mul_nonneg hP hs)) hg

theorem pth_third_sum_const (Cf C₁ : ℝ) (m : ℕ) (z : ℝ) (hC : 0 ≤ C₁)
    (hg : (256 * 80000 * (2 + |Cf|) * |C₁|^3) * logScale N ^ (2 + m*3) * L.I.P *
      (scTau N * charge N * L.I.h^2 * (charge N / z^2 / L.I.h^3 + 2*N*scTau N / L.I.h)) ≤
        tiny L (1/100)) :
    4 * scTau N * (L.I.h * ((64 * charge N * pth_third_B L z (C₁ * logScale N ^ m)) *
      ((2 + |Cf|) * L.I.h * (C₁ * logScale N ^ m * L.I.P)))) ≤ tiny L (1/100) := by
  rw [abs_of_nonneg hC] at hg
  refine le_trans (le_of_eq ?_) hg
  unfold pth_third_B
  rw [pow_add, pow_mul]
  ring

end ChaosF.Proofs
