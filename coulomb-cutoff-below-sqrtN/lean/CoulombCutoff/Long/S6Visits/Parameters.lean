module

public import CoulombCutoff.Long.S1Intro.Defs

/-!
# The scales `d_*` and `H` of the proof of Theorem 3 (rev3 §6.1)

Realises the parameters of rev3 §6.1 (L2040-2045; node B.6.2, R3.6.2): `d_* = (p η / (N² ε³))^{1/3}`,
`H = d_* ε / η`, and the printed claims "`η ≪ d_* ≪ 1`, `p d_* ≪ 1`, `H ≤ η`" together with the
identification `d_* = N^{-δ_β + 10κ/126}` of L2133 (R3.6.6). Here `p = pLong β κ N`, `η = etaScale β N`,
`ε = cutoffScale β N`, `L = N^{1/42}` (B.1.12).

`A ≪ B` is read as in `largecost_inequalities`: `A ≤ L^{-c} B` for some `c > 0` depending on
`β, κ` (the quantities are pure powers of `N`, so the implicit constant is `1` and the claim holds
for every `N ≥ 1`). `κ ∈ (0, 10^{-5})` as in rev3 §2.2 (L610).

Main declarations: `dStar`, `visitStep`, `visit_parameters`, `dStar_eq_rpow`.
-/

@[expose] public section

namespace CoulombCutoff

/-- rev3 §6.1 (L2040-2041): `d_* = (p η / (N² ε³))^{1/3}` (B.6.2). -/
noncomputable def dStar (β κ : ℝ) (N : ℕ) : ℝ :=
  (pLong β κ N * etaScale β N / ((N : ℝ) ^ 2 * cutoffScale β N ^ 3)) ^ (1 / 3 : ℝ)

/-- rev3 §6.1 (L2042): the step `H = d_* ε / η` into which the interval is divided (B.6.2). -/
noncomputable def visitStep (β κ : ℝ) (N : ℕ) : ℝ :=
  dStar β κ N * cutoffScale β N / etaScale β N

/-- **The ordering of the scales** (rev3 L2043-2045, R3.6.2; B.6.2): for `β ∈ [1/2, 14/25]`,
`κ ∈ (0, 10^{-5})` there is `c > 0` with `η ≤ L^{-c} d_*`, `d_* ≤ L^{-c}`, `p d_* ≤ L^{-c}` and
`H ≤ η`, for all `N ≥ 1`. -/
theorem visit_parameters {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N →
      etaScale β N ≤ lScale N ^ (-c) * dStar β κ N ∧
      dStar β κ N ≤ lScale N ^ (-c) ∧
      pLong β κ N * dStar β κ N ≤ lScale N ^ (-c) ∧
      visitStep β κ N ≤ etaScale β N := by
  sorry

/-- rev3 L2133 (R3.6.6, Q14; B.6.2): `d_* = N^{-δ_β + 10κ/126}` for `N ≥ 1`. -/
theorem dStar_eq_rpow (β κ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    dStar β κ N = (N : ℝ) ^ (-deltaBeta β + 10 * κ / 126) := by
  sorry

end CoulombCutoff
