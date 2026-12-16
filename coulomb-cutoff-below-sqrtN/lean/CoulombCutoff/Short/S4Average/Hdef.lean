module

public import CoulombCutoff.Short.S4Average.Defs
public import CoulombCutoff.Short.S4Average.Caps

/-!
# The visit counters `I` and `H`

Realises the definitions at rev4 L576-582 (node A.S4.7; R4.4.7): with `r₀ = (Nτ)^{-1/2}`,
`I := ∫_{-τ log²N}^{τ log²N} e^{-|s|/τ} r₀² (r₀² + |R_s|²)^{-3/2} ds` and
`H := I/(1+I) + (1 + |R_0|²/m²)^{-2}`, and the claim `N ‖H‖_{row,1} ≲ 1` "since
`N τ r₀² = N m³ = 1`".
Lean form: `AvgCtx.Iint`, `AvgCtx.Hvisit`; `Hvisit_row_le` states `0 ≤ H ≤ 2`, the symmetry
`H(z,z') = H(z',z)` (both are hypotheses of Lemma 4, A.S3.8, see Q8) and the row bound
`N ∫ H(z,·) dμ_t ≤ C (log N)^κ` (the `≲` of §3, which allows a power of `log N`).
Differs from the paper: the symmetry and `H ≤ 2` are stated (needed by `OmitStatement`).

Main declarations: `AvgCtx.Iint`, `AvgCtx.Hvisit`, `Hvisit_row_le`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- `I(z, z') = ∫_{-τ log²N}^{τ log²N} e^{-|s|/τ} r₀² (r₀² + |R_s|²)^{-3/2} ds`
(rev4 L577; A.S4.7). -/
noncomputable def AvgCtx.Iint (c : AvgCtx) (N : ℕ) (t : ℝ) (z z' : Phase) : ℝ :=
  ∫ s in (-(tauScale N * Real.log N ^ 2))..(tauScale N * Real.log N ^ 2),
    Real.exp (-|s| / tauScale N) * r0Scale N ^ 2 /
      (r0Scale N ^ 2 + ‖c.relPos t s z z'‖ ^ 2) ^ (3 / 2 : ℝ)

/-- `H := I/(1+I) + (1 + |R_0|²/m²)^{-2}` (rev4 L578; A.S4.7). -/
noncomputable def AvgCtx.Hvisit (c : AvgCtx) (N : ℕ) (t : ℝ) (z z' : Phase) : ℝ :=
  c.Iint N t z z' / (1 + c.Iint N t z z') + (1 + ‖z.1 - z'.1‖ ^ 2 / mScale N ^ 2) ^ (-2 : ℝ)

/-- **`H` is admissible for Lemma 4 and `N ‖H‖_{row,1} ≲ 1`** (A.S4.7; R4.4.7). -/
theorem Hvisit_row_le :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ C₇ κ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      (∀ z z', 0 ≤ c.Hvisit N t z z' ∧ c.Hvisit N t z z' ≤ 2) ∧
      (∀ z z', c.Hvisit N t z z' = c.Hvisit N t z' z) ∧
      (∀ z, (N : ℝ) * ∫ z', c.Hvisit N t z z' ∂(vlasovMeasure c.f t) ≤
        C₇ * Real.log N ^ κ) := by
  sorry

end CoulombCutoff
