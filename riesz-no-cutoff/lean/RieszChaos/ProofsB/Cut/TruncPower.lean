module

public import RieszChaos.ProofsB.IndCShell

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory

/-- The explicit cutoff used in the final prediction argument. -/
noncomputable def cut_threshold (N : ℕ) := (N : ℝ) ^ (-(1 : ℝ) / 200)

/-- The 64th moment gives the exact loss in the truncation step, including
the power loss in its input norm. -/
theorem cut_trunc_power {N : ℕ} (hN : 1 ≤ N) (A B η : ℝ) (hA : 0 ≤ A) :
    B * (N : ℝ) ^ ((49 : ℝ) / 100) *
      Real.sqrt ((A * (N : ℝ) ^ (η - 3 / 100) / cut_threshold N) ^ (2 * 32)) =
    B * A^32 * (N : ℝ) ^ (32 * η - 31 / 100) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  unfold cut_threshold
  rw [Nat.mul_comm 2, pow_mul, Real.sqrt_sq (by positivity), mul_div_assoc,
    ← Real.rpow_sub hn, mul_pow, ← Real.rpow_mul_natCast hn.le]
  rw [show 32 * η - 31 / 100 =
    49 / 100 + (η - 3 / 100 - -(1 : ℝ) / 200) * ((32 : ℕ) : ℝ) by norm_num; ring,
    Real.rpow_add hn]
  ring

end RieszChaos.ProofsB
