module

public import CoulombCutoff.Short.S4Average.AssemblyDefs

/-!
# Assembly, clause 1: polynomial bound on `Q`

Realises the sentence "The same formulas give polynomial bounds on `𝔇_N P` for velocities bounded
by `N²`" (rev4 L739-746; node A.S4.23a, first clause of `averaging_core`): for a context fitting
the data, `|Q(t, Z)| ≤ N^κ` for `t ∈ [0,T]` and `|V_i| ≤ N²`. Route: `|U| ≲ ε^{-2}`, `|B^l|`,
`|g^l| ≲ N^{O(1)}` (`gP_sup_bound`-type bounds), `|ΔF_i| ≲ N ε^{-2}`, `0 ≤ w ≤ 1`, and
`|𝔇_N(w_i w_j)| ≲ N^{O(1)}` (WeightDeriv), summed over `N²` pairs.

Main declaration: `Qfixed_poly_bound`.
-/

@[expose] public section

namespace CoulombCutoff

/-- **Clause 1 of Proposition 3** (A.S4.23a): polynomial bound on `Qfixed` for velocities
`≤ N²`, with `κ, N₁` depending only on `χ, ω, T, c', C, Ψ`. -/
theorem Qfixed_poly_bound :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ κ : ℝ, ∃ N₁ : ℕ, ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
      ∀ N : ℕ, N₁ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ Z : Config N,
        (∀ i, ‖(Z i).2‖ ≤ (N : ℝ) ^ 2) → |c.Qfixed N t Z| ≤ (N : ℝ) ^ κ := by
  sorry

end CoulombCutoff
