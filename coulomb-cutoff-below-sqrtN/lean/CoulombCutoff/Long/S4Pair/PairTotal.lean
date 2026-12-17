module

public import CoulombCutoff.Long.S4Pair.Rowg

/-!
# rev3 §4.2: totals over pairs (`eq:pairtotal`, node B.4.5)

Realises `eq:pairtotal` (rev3 L1153-1167): on `eq:occ`, with parameter `A`,
`|∑_{i<j} P^τ_{ij}| + |∑_{i<j} B^τ_{ij}| ≪ p` and `N⁻¹ |∑_{i<j} U^{K_ε - K^τ}_{ij}| ≲ A p`
(the constant in front of `A p` independent of `A` and of the occupation constants; "only the last
operator norm enters it").  Route: `eq:glz` for `N P^τ/τ`, `N B^τ`, `U^{K_ε-K^τ}` (A.I6.5)
= rev4 A.S4.6.

Lean form: `PairFixedTime`; `≪ p` is `≤ CA L^{-c₁} p` with `c₁` the `≪` exponent of the shell;
`≲ A p` is `≤ C A p` with `C` before `A`.
Differs from the paper: the sums are over unordered pairs `i < j` as printed.

Main declarations: `PairTotalStatement`, `pairtotal_bound`.
-/

@[expose] public section

namespace CoulombCutoff

/-- **`eq:pairtotal`** (rev3 L1153-1167; B.4.5); see the module docstring. -/
def PairTotalStatement : Prop :=
  PairFixedTime fun N _ c₁ C A CA e t Z =>
    |pairwiseSum (e.primP N (tauLong e.β e.κ N) t) Z| +
        |pairwiseSum (e.primB N (tauLong e.β e.κ N) t) Z| ≤
      CA * lScale N ^ (-c₁) * pLong e.β e.κ N ∧
    (N : ℝ)⁻¹ * |pairwiseSum (e.UDiff N t) Z| ≤ C * A * pLong e.β e.κ N

/-- rev3 `eq:pairtotal` (L1153-1167; B.4.5). Route: `eq:glz`, Schur, Young (= A.S4.6). -/
theorem pairtotal_bound : PairTotalStatement := by
  sorry

end CoulombCutoff
