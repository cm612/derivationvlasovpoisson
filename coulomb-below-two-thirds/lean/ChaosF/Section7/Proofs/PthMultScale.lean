module

public import ChaosF.Section7.RestartDefs

/-! # Power bounds for the multiplier excess and its tube count -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7

private theorem pth_mult_ff {N : ℕ} (hp : (0 : ℝ) < N) :
    ff N = (N : ℝ) ^ (1 - (100194 + 2 * 501919) * eta) := by
  unfold ff scTau scRf powScale
  nth_rw 1 [← Real.rpow_one (N : ℝ)]
  simp only [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
  congr 1
  push_cast
  ring

private theorem pth_mult_GG {N : ℕ} (hp : (0 : ℝ) < N) :
    GG N = (N : ℝ) ^ (-1 + (2 / 50 - 100194 + 2 * 501919) * eta) := by
  unfold GG gz gg charge scTau scRf powScale
  rw [← Real.rpow_neg_one]
  simp only [← Real.rpow_mul_natCast hp.le, ← Real.rpow_sub hp, ← Real.rpow_add hp]
  congr 1
  push_cast
  ring

theorem pth_mult_scale {N : ℕ} (hN : 2 ≤ N) (L : Restart N) (hl : L.Outer ∨ L.InnerL) :
    (N * L.ℓ * scRho N * (ff N * GG N ^ 4)) ≤
      powScale (-30000) N * (likelihoodScale N * L.I.h) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp := zero_lt_one.trans_le hn
  rcases hl with ⟨hh, _, hℓ, _⟩ | ⟨hh, _, hℓ, _⟩ <;>
    rw [hh, hℓ, pth_mult_ff hp, pth_mult_GG hp] <;>
    simp only [scTau, sch1, scH, scRho, likelihoodScale, powScale] <;>
    nth_rw 1 [← Real.rpow_one (N : ℝ)] <;>
    simp only [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp] <;>
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])

theorem pth_mult_tube_scale {N : ℕ} (hN : 2 ≤ N) :
    N * scTau N * (powScale (-340000) N) ^ 2 * ff N * (powScale (-80000) N) ^ 4 ≤ 1 := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp := zero_lt_one.trans_le hn
  rw [pth_mult_ff hp]
  unfold scTau powScale
  nth_rw 1 [← Real.rpow_one (N : ℝ)]
  simp only [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
  exact Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num [eta])

end ChaosF.Proofs
