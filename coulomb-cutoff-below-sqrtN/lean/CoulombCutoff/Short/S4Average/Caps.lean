module

public import CoulombCutoff.Short.S4Average.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Dyadic shells and pointwise caps: `eq:caps`

Realises `eq:caps` (rev4 (4.3), L534-546; node A.S4.4; R4.4.4): decompose `K^τ` smoothly into
dyadic shells `ε ≤ r ≤ 2τ` "including the innermost ball".  On each shell the uncentred terms
satisfy `|P^l| + l|B^l| ≲ 1/(N r ⟨u⟩)` and `|g^l| ≲ l/(N r²)`, the last gaining `1/⟨u⟩` for
`l = τ`; the terms subtracted in centring cost `O(l r/N)` each.
Lean form: shell radii `r_k = 2^k ε`, `k ≤ shellCount N` (`r_K ≥ 2τ`); the shell kernel is
`(χ(|x|/r_k) - χ(|x|/r_{k-1})) K^τ(x)` (`k = 0`: `χ(|x|/ε) K^τ`), so that the shells sum to `K^τ`
(`shellKernel_sum`).  Bounds for `l ∈ {m, τ}`, with an absolute constant `C₄` (no logs) uniform in
the shell.  The uncentred primitives are `primPUncQ`, `primBUncQ`; the gradient bound is for the
uncentred `g`; the centring cost is the pointwise bound on `P - P_unc`, `l (B - B_unc)`.
Differs from the paper: the paper's shell partition is unspecified ("smoothly"); this one is
explicit.  The centring cost for the *gradient*, `‖∇_v(P^l - P^l_unc)‖ ≲ l r_k/N` per shell, is the last
clause (REVIEW_FINDINGS F24'; the paper does not state it), and `gP_crude_bound` is the crude
sup bound `‖g^l‖ ≤ N^κ` of the full `g^l`.

Main declarations: `shellScale`, `shellCount`, `AvgCtx.shellKernel`, `shellKernel_sum`,
`caps_bound`, `gP_crude_bound`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- Shell radius `r_k = 2^k ε` (A.S4.4). -/
noncomputable def shellScale (N k : ℕ) : ℝ := 2 ^ k * shortCutoff N

/-- Index of the last shell: `⌈log₂(2τ/ε)⌉` (A.S4.4). -/
noncomputable def shellCount (N : ℕ) : ℕ := ⌈Real.logb 2 (2 * tauScale N / shortCutoff N)⌉₊

/-- The `k`-th shell of `K^τ` (A.S4.4). -/
noncomputable def AvgCtx.shellKernel (c : AvgCtx) (N k : ℕ) (x : Pos) : Pos :=
  (if k = 0 then c.χ (‖x‖ / shellScale N 0)
    else c.χ (‖x‖ / shellScale N k) - c.χ (‖x‖ / shellScale N (k - 1))) • c.Ktau N x

/-- The shells sum to `K^τ` (telescoping; `χ = 1` on `[0,1]`, `K^τ` supported in `|x| ≤ 2τ`). -/
theorem shellKernel_sum {c : AvgCtx} (hχ : IsCutoffProfile c.χ) {N : ℕ} (hN : 1 ≤ N) (x : Pos) :
    ∑ k ∈ Finset.range (shellCount N + 1), c.shellKernel N k x = c.Ktau N x := by
  sorry

/-- **`eq:caps`** (A.S4.4; R4.4.4). -/
theorem caps_bound :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ C₄ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ l : ℝ, (l = mScale N ∨ l = tauScale N) →
    ∀ k : ℕ, k ≤ shellCount N → ∀ z z' : Phase,
      |c.primPUncQ (c.shellKernel N k) N l t z z'| +
          l * |c.primBUncQ (c.shellKernel N k) N l t z z'| ≤
        C₄ / (N * shellScale N k * angleBr (z.2 - z'.2)) ∧
      ‖gradV (c.primPUncQ (c.shellKernel N k) N l t) z z'‖ ≤
        C₄ * l / (N * shellScale N k ^ 2) ∧
      (l = tauScale N → ‖gradV (c.primPUncQ (c.shellKernel N k) N l t) z z'‖ ≤
        C₄ * l / (N * shellScale N k ^ 2 * angleBr (z.2 - z'.2))) ∧
      |c.primPQ (c.shellKernel N k) N l t z z' - c.primPUncQ (c.shellKernel N k) N l t z z'| +
          l * |c.primBQ (c.shellKernel N k) N l t z z' -
            c.primBUncQ (c.shellKernel N k) N l t z z'| ≤
        C₄ * l * shellScale N k / N ∧
      ‖gradV (fun y y' => c.primPQ (c.shellKernel N k) N l t y y' -
          c.primPUncQ (c.shellKernel N k) N l t y y') z z'‖ ≤
        C₄ * l * shellScale N k / N := by
  sorry

/-- **Crude sup bound on the full `g^l`** (REVIEW_FINDINGS F24'): `‖g^l_{zz'}‖ ≤ N^κ` for
`l ∈ {m, τ}`, used for the deterministic bounds on the bad colourings. -/
theorem gP_crude_bound :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ κ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ l : ℝ, (l = mScale N ∨ l = tauScale N) → ∀ z z' : Phase,
      ‖c.gP N l t z z'‖ ≤ (N : ℝ) ^ κ := by
  sorry

end CoulombCutoff
