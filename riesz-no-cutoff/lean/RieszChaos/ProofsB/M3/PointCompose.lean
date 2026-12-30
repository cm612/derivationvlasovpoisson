module

public import RieszChaos.ProofsB.M3.ComposeJets
public import RieszChaos.ProofsB.M3.KernelFieldJets
public import RieszChaos.ProofsB.M3.KernelScoreJets

@[expose] public section

namespace RieszChaos.ProofsB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Position increments cost at most one power of `(r+u)/r` per derivative. -/
theorem mthree_pos_comp_jets {p : E → Pos} {g : Pos → Pos}
    (hp : ContDiff ℝ 3 p) (hg : ContDiff ℝ 3 g) (q : E)
    {C B r u : ℝ} (hC : 0 ≤ C) (hr : 0 < r) (hu : 0 ≤ u)
    (hpB : ∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j p q‖ ≤ C * u)
    (hgB : ∀ j ≤ 3, ‖iteratedFDeriv ℝ j g (p q)‖ ≤ B * r ^ (-(j : ℝ))) :
    ∀ k ≤ 3, ‖iteratedFDeriv ℝ k (g ∘ p) q‖ ≤
      6 * (max 1 C) ^ 3 * B * ((r + u) / r) ^ k := by
  let L := (r + u) / r
  have hL : 1 ≤ L := (le_div_iff₀ hr).2 (by linarith)
  have hp' (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ 3) :
      ‖iteratedFDeriv ℝ j p q‖ ≤ C * r * L ^ j := by
    refine (hpB j hj hjn).trans ?_
    calc
      C * u ≤ C * (r + u) := by gcongr; linarith
      _ = C * r * L := by dsimp [L]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by simpa using pow_le_pow_right₀ hL hj) (mul_nonneg hC hr.le)
  have h6 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  simpa only [h6, L] using
    mthree_norm_comp_jets hp hg q hr (zero_le_one.trans hL) hp' hgB

theorem mthree_uniform_comp_jets {p : E → Phase} {g : Phase → Pos}
    (hp : ContDiff ℝ 3 p) (hg : ContDiff ℝ 3 g) (q : E) {C B : ℝ}
    (hpB : ∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j p q‖ ≤ C)
    (hgB : ∀ j ≤ 3, ‖iteratedFDeriv ℝ j g (p q)‖ ≤ B) :
    ∀ k ≤ 3, ‖iteratedFDeriv ℝ k (g ∘ p) q‖ ≤ 6 * (max 1 C) ^ 3 * B := by
  have h6 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  simpa only [one_pow, Real.one_rpow, mul_one, h6] using
      mthree_norm_comp_jets hp hg q (r := 1) (L := 1) zero_lt_one zero_le_one
        (by simpa using hpB) (by simpa using hgB)

end RieszChaos.ProofsB
