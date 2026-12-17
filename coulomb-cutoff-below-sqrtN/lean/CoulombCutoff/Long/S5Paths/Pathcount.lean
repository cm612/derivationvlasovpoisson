module

public import CoulombCutoff.Long.S5Paths.Partner

/-!
# rev3 §5.3: counting encounters (`eq:pathcount`, node B.5.7)

Realises `eq:pathcount` (rev3 L1688-1696, "we claim"): for each `i, J, l` the number of distinct `j`
coming within `l` of `i` at relative speed in `[U, 2U]` during `J` is at most
`L^{-δ} N l U H η`, for the global scales (`J = [0,T]`, `H = 1`, dyadic `U ∈ [L^{-4.73}, R]`) and the
local scales (`R ≤ U ≤ N²`, `H = R/min(U,1)`).  The shell bound `C/(N l U)` converts it into an
impulse `≤ C L^{-δ} H η`; summing over `J` and dyadic scales gives `O(L^{-δ} η log² N) = o(η)`.
Deduction from `eq:partner` (B.5.8): net of cardinality `exp(O(L^θ log N))` at precision `H ξ`,
`eq:pathtube` with radius `C(l + Hξ)`, binomial tails (L1720-1750).

Lean form: `PathProb`, up to the stops, `l ∈ [ε, b]` (shells up to `b`; for smaller `l` monotonicity),
counted by `encounterCountLong` (distinct `j`, D14).
Differs from the paper: the count is over `[a, min(a + L_J, ts)]` (the part reached before the stops,
L1693-1694); the range of `l` is `[ε, b]`.

Main declarations: `PathCountStatement`, `pathcount_bound`.
-/

@[expose] public section

namespace CoulombCutoff

/-- **`eq:pathcount`** (rev3 L1688-1696; B.5.7); see the module docstring. -/
def PathCountStatement : Prop :=
  PathProb fun N pd _ _ Δ _ ts Z₀ =>
    ∃ U H a LJ : ℝ, IsPathScale (rangeOf pd.β) N pd.T Δ U H a LJ ∧ a ≤ ts ∧ ∃ i : Fin N,
    ∃ l : ℝ, cutoffScale pd.β N ≤ l ∧ l ≤ (rangeOf pd.β).bsc N ∧
      lScale N ^ (-deltaPath) * N * l * U * H * etaScale pd.β N <
        (encounterCountLong pd.Φ Z₀ i a (min (a + LJ) ts) l U : ℝ)

/-- rev3 `eq:pathcount` (L1688-1696; B.5.7). Route: from `eq:partner` (B.5.8), net,
`eq:pathtube`. -/
theorem pathcount_bound : PathCountStatement := by
  sorry

end CoulombCutoff
