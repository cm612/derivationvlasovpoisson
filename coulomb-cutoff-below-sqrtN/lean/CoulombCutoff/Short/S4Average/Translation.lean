module

public import CoulombCutoff.Short.S4Average.Defs

/-!
# Translation of the integrals: `eq:translation`

Realises `eq:translation` (rev4 (4.2), L507-512; node A.S4.2; R4.4.2, Q10):
`𝔇_N P^l_{ij} = -U_{ij}/N + B^l_{ij} + g^l_{ij}·ΔF_i + g^l_{ji}·ΔF_j`, `g^l = ∇_v P^l`.
Lean form: along the particle flow `Φ` of `K_ε` (`IsParticleFlow`), for `i ≠ j`, the derivative of
`s ↦ P^l_{ij}(t+s, Φ_s Z)` at `s = 0` (`HasDNDerivAt`, time derivative included) exists and equals
the right-hand side, for Lebesgue-almost every `Z ∈ (ℝ⁶)^N` (the kernel `K^τ` is only
Lipschitz, so `g^l` exists a.e.; the paper's "derivatives are understood almost everywhere").
`ΔF_i` is `forceDefect`; `g_{ji}` is `gP (z_j) (z_i)`, i.e. the paper's `P` is used symmetric.
Differs from the paper: the a.e. quantifier is explicit; the statement is at a fixed time `t` in
`(-1/2, T + 1/2)` with `l ≤ 1/2` (so that `P^l` at `t` only uses data up to `t + l < T + 1`,
REVIEW_FINDINGS F22), for `N` with `τ ≤ 1/2` and `τ log² N ≤ 1/2`; it is an internal lemma of the
assembly (the identity along trajectories is derived from it in `Assembly.lean`); the cancellation of the `∂_x` terms
(Q10) is part of the proof.

Main declaration: `DN_primitive_eq`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **`eq:translation`** (A.S4.2; R4.4.2, Q10). -/
theorem DN_primitive_eq :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∀ N : ℕ, 2 ≤ N → tauScale N ≤ 1 / 2 → tauScale N * Real.log N ^ 2 ≤ 1 / 2 →
    ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ →
    ∀ l : ℝ, 0 < l → l ≤ 1 / 2 → ∀ t ∈ Set.Ioo (-1 / 2 : ℝ) (T + 1 / 2), ∀ i j : Fin N, i ≠ j →
      ∀ᵐ Z ∂(volume : Measure (Config N)),
        HasDNDerivAt Φ (fun s Z => c.primP N l s (Z i) (Z j)) t Z
          (-(c.Ukernel (c.Ktau N) t (Z i) (Z j)) / N + c.primB N l t (Z i) (Z j)
            + inner ℝ (c.gP N l t (Z i) (Z j)) (forceDefect c.ω c.f t Z i)
            + inner ℝ (c.gP N l t (Z j) (Z i)) (forceDefect c.ω c.f t Z j)) := by
  sorry

end CoulombCutoff
