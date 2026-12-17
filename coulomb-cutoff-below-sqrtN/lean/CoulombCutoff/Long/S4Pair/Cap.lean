module

public import CoulombCutoff.Long.S4Pair.Defs
public import CoulombCutoff.Short.S4Average.Caps

/-!
# rev3 §4.2: pointwise caps on a dyadic shell (`eq:cap`, node B.4.3)

Realises `eq:cap` (rev3 L1126-1141; the analogue of rev4 `caps_P`, A.S4.4, with `g_t`): decompose
`K^τ` smoothly into dyadic shells `ε ≤ r ≤ 2τ` including a last (innermost) ball.  On one shell the
two-body terms vanish without a visit to `|R_s| ≤ Cr` and satisfy
`|P^l| + l|B^l| ≼ 1/(N r ⟨u⟩)`, `|h^l| + l⁻¹|g^l| ≼ 1/(N r²)`, "for `r ≤ 2l` the last estimate
gains a factor `⟨u⟩⁻¹`" (L1138-1139; used in the short average, L1467), and the one-body terms
cost `≼ l r/N` each, for `l ∈ {τ, m}`.

Lean form: shell radii `r_k = 2^k ε` (`ε = N^{-β}`), `k ≤ shellCountLong`, shell kernel
`(χ(|x|/r_k) - χ(|x|/r_{k-1})) K^τ(x)` (`k = 0`: `χ(|x|/ε) K^τ`; the shells sum to `K^τ`,
`shellKernelLong_sum`).  The uncentred primitives are the rev4 `primPUncQ`, `primBUncQ` with
`ψ = ψ_t = ∇_v log g_t`; the one-body (centring) terms are the differences with the centred
`primPQ`, `primBQ`.  Gradients of the shell primitives are `gradV`, `gradX`.  The bounds are
deterministic in `(z, z')` (as rev4), with a constant `C` and loss `L^σ` (`≼`).
Differs from the paper: the shell partition ("smoothly") is the explicit one above; the paper
does not state the gradient clause for the centring terms; the visit radius is `2 r_k` (support).

Main declarations: `shellScaleLong`, `shellCountLong`, `shellKernelLong`, `shellKernelLong_sum`,
`CapStatement`, `cap_bound_long`.
-/

@[expose] public section

namespace CoulombCutoff

/-- Shell radius `r_k = 2^k ε` (rev3 L1126). -/
noncomputable def shellScaleLong (β : ℝ) (N k : ℕ) : ℝ := 2 ^ k * cutoffScale β N

/-- Index of the last shell, `⌈log₂(2τ/ε)⌉`. -/
noncomputable def shellCountLong (β κ : ℝ) (N : ℕ) : ℕ :=
  ⌈Real.logb 2 (2 * tauLong β κ N / cutoffScale β N)⌉₊

/-- The `k`-th shell of `K^τ` (L1126-1127). -/
noncomputable def PairEnv.shellKernelLong (e : PairEnv) (N k : ℕ) (x : Pos) : Pos :=
  (if k = 0 then e.χ (‖x‖ / shellScaleLong e.β N 0)
    else e.χ (‖x‖ / shellScaleLong e.β N k) - e.χ (‖x‖ / shellScaleLong e.β N (k - 1))) •
    e.Ktau N x

/-- The shells sum to `K^τ` (telescoping). -/
theorem shellKernelLong_sum (e : PairEnv) (hχ : IsCutoffProfile e.χ) {N : ℕ} (hN : 1 ≤ N) (x : Pos) :
    ∑ k ∈ Finset.range (shellCountLong e.β e.κ N + 1), e.shellKernelLong N k x = e.Ktau N x := by
  sorry

/-- **`eq:cap`** (rev3 L1126-1141; B.4.3); see the module docstring. -/
def CapStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ σ : ℝ, 0 < σ → ∃ C : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε → N₀ ≤ N →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ l : ℝ, (l = mLong β κ N ∨ l = tauLong β κ N) →
    ∀ k : ℕ, k ≤ shellCountLong β κ N → ∀ z z' : Phase,
      let e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩
      let Q := e.shellKernelLong N k
      let c₀ := e.ctx
      -- two-body terms vanish without a visit to `|R_s| ≤ 2 r_k`
      ((∀ s ∈ Set.Icc (0 : ℝ) l, 2 * shellScaleLong β N k < ‖c₀.relPos t s z z'‖) →
        c₀.primPUncQ Q N l t z z' = 0 ∧ c₀.primBUncQ Q N l t z z' = 0) ∧
      -- `|P^l| + l|B^l| ≼ 1/(N r ⟨u⟩)`
      (|c₀.primPUncQ Q N l t z z'| + l * |c₀.primBUncQ Q N l t z z'| ≤
        C * lScale N ^ σ / (N * shellScaleLong β N k * angleBr (z.2 - z'.2))) ∧
      -- `|h^l| + l⁻¹ |g^l| ≼ 1/(N r²)`
      (‖gradX (c₀.primPUncQ Q N l t) z z'‖ + l⁻¹ * ‖gradV (c₀.primPUncQ Q N l t) z z'‖ ≤
        C * lScale N ^ σ / (N * shellScaleLong β N k ^ 2)) ∧
      -- for `r ≤ 2l` the last estimate gains `⟨u⟩⁻¹`: `|h^l| + l⁻¹ |g^l| ≼ 1/(N r² ⟨u⟩)`
      (shellScaleLong β N k ≤ 2 * l →
        ‖gradX (c₀.primPUncQ Q N l t) z z'‖ + l⁻¹ * ‖gradV (c₀.primPUncQ Q N l t) z z'‖ ≤
          C * lScale N ^ σ / (N * shellScaleLong β N k ^ 2 * angleBr (z.2 - z'.2))) ∧
      -- one-body terms cost `≼ l r/N` each in `P^l, l B^l, h^l, g^l`
      (|c₀.primPQ Q N l t z z' - c₀.primPUncQ Q N l t z z'| +
          l * |c₀.primBQ Q N l t z z' - c₀.primBUncQ Q N l t z z'| ≤
        C * lScale N ^ σ * l * shellScaleLong β N k / N) ∧
      (‖gradX (c₀.primPQ Q N l t) z z' - gradX (c₀.primPUncQ Q N l t) z z'‖ +
          ‖gradV (c₀.primPQ Q N l t) z z' - gradV (c₀.primPUncQ Q N l t) z z'‖ ≤
        C * lScale N ^ σ * l * shellScaleLong β N k / N)

/-- rev3 `eq:cap` (L1126-1141; B.4.3). Route: rev4 `caps_P` (A.S4.4) with `g_t`. -/
theorem cap_bound_long : CapStatement := by
  sorry

end CoulombCutoff
