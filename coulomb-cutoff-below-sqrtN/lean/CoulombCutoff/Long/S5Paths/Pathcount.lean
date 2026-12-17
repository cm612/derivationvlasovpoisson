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

Lean form: `PathProb`, up to the stops, for every scale (`IsPathScale`), every `i` and every
`l ∈ [ε, b]`, counted by `encounterCountLong` (distinct `j`, D14).
Differs from the paper: the count is over `[a, min(a + L_J, ts)]` (the part reached before the stops,
L1693-1694); the printed "for each `i, J, l`" is read for `l ∈ [ε, b]`.  Justification: the claim is
used only through the shell bound `C/(N l U)` on the dyadic shells of radius `l ∈ [ε, b]`
("dyadic shells up to `b`, including the ball at `ε`", L1635: `G` vanishes beyond `b`, and the
ball of radius `ε` is the shell `l = ε`), and its proof divides by `N l U H η` using `ε ≤ l ≤ b`
(the terms `b/η` and `1/l ≤ 1/ε = N η²`, L1737-1745).  For `l → 0` the printed bound
`L^{-δ} N l U H η` tends to `0` while a single encounter at distance below `l` is likely, so the
statement for all `l > 0` is false; for large `l` (`l ≳ L^{δ} η`, `U ≥ 1`) the expected count
`N H U min(U³,1) l²` (`eq:pathtube`) exceeds the linear bound.

Main declarations: `PathCountStatement`, `pathcount_of_partner`, `pathcount_bound`.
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

/-- **`eq:pathcount` from `eq:partner`** (rev3 L1720-1750; B.5.7): net of the possible errors at
precision `Hξ` (size `exp(O(L^θ log N))`, `theta_add_z_lt_std/ext`), `eq:pathtube` with radius
`C(l + Hξ)` for each representative conditionally on `z_i`, binomial tails, the comparison of laws
at local starts, and the exponents `b_over_eta`, `pathcount_theta_term_std/ext`,
`pathcount_M_term_std/ext` (B.5.12). -/
theorem pathcount_of_partner (hp : PartnerStatement) (hpt : PathtubeStatement) :
    PathCountStatement := by
  sorry

/-- rev3 `eq:pathcount` (L1688-1696; B.5.7): `pathcount_of_partner` applied to `partner_bound`
(B.5.8) and `pathtube_bound` (B.5.5). -/
theorem pathcount_bound : PathCountStatement :=
  pathcount_of_partner partner_bound pathtube_bound

end CoulombCutoff
