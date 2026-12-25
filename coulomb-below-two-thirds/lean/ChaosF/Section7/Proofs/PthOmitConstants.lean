module

public import ChaosF.Section7.RestartDefs

/-! # Numerical constants in the omission of suffix forces -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7

theorem pth_omit_small_const {N : ℕ} (hN : 2 ≤ N) (L : Restart N)
    (hP : 0 ≤ L.I.P) (C Cf Λ r : ℝ) (hc : 0 ≤ C) (hr : r ≤ 9 * logScale N) :
    2*scTau N*(charge N * scTau N * C)*
      (4 * r * N * scTau N * (4 * (1 + |Cf|) * Λ^2 * L.I.P)) ≤
    (288 * C * (1+|Cf|)) * logScale N * Λ^2 * L.I.P * scTau N ^ 3 := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn _
  have hq : 0 < charge N := by unfold charge; positivity
  calc
    _ = r * (32 * C * (1+|Cf|) * Λ^2 * L.I.P * scTau N^3) := by
      unfold charge
      field_simp
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hr (by positivity)).trans_eq (by ring)

theorem pth_omit_cap_const {N : ℕ} (hN : 2 ≤ N) (F : Pred) (L : Restart N)
    (hP : 0 ≤ L.I.P) (A Cf C₁ r : ℝ) (m : ℕ) (hA : 0 ≤ A)
    (hr : r ≤ 9 * logScale N) (hl : 0 ≤ logScale N) :
    8 * A * logScale N *
      (4 * (2 * r * (4 * (1+|Cf|) * (C₁ * logScale N ^ m)^2 * L.I.P))) * sStar2 F.E N ≤
    (1 + 2304 * A * (1 + |Cf|) * C₁^2) * logScale N ^ (m*2+2) *
      (L.I.P * sStar2 F.E N) := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hε : 0 < F.E.ε N := Real.rpow_pos_of_pos hn _
  have hs : 0 ≤ sStar2 F.E N := by unfold sStar2 charge; positivity
  calc
    _ = r * (256 * A * logScale N * (1+|Cf|) * (C₁ * logScale N ^ m)^2 *
        L.I.P * sStar2 F.E N) := by ring
    _ ≤ _ := by
      rw [pow_add,pow_mul]
      refine (mul_le_mul_of_nonneg_right hr (by positivity)).trans ?_
      rw [add_mul,add_mul]
      exact le_add_of_nonneg_of_le (by positivity) (le_of_eq (by ring))

end ChaosF.Proofs
