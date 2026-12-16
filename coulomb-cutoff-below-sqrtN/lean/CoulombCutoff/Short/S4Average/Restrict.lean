module

public import CoulombCutoff.Short.S4Average.Active
public import CoulombCutoff.Short.S4Average.Good

/-!
# Restriction to `𝒢`

Realises rev4 L659-663 (node A.S4.16; R4.4.16): in `eq:translation`, the long derivative sum
`∑_{i,j} w_i w_j g_{ij} · ΔF_i` is restricted to `i, j ∈ 𝒢` at a cost `≲ D₀² τ M² = o(1)` per
omitted label, by `eq:active`.
Lean form: `AvgCtx.longSum` is the sum before restriction (`ΔF_i = forceDefect`), `AvgCtx.lastSum`
(`Defs.lean`) the restricted one (`ΔF_i = ∑_{k≠i} C_{ik}`); the statement is deterministic:
given `ActiveBounds` with constant `K` and `w_i = 1` on `𝒢`, the difference is at most
`2 |𝒢ᶜ| (K D₀ M)(K D₀ τ M)`.
Differs from the paper: the cost is made explicit (factor 2 for omitted `i` and omitted `j`).

Main declarations: `AvgCtx.longSum`, `restrict_good_cost`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The long derivative sum `∑_{i≠j} w_i w_j g^τ_{ij} · ΔF_i` (rev4 L662; A.S4.16). -/
noncomputable def AvgCtx.longSum (c : AvgCtx) (N : ℕ) (t : ℝ) (Z : Config N) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, c.weight N t Z i * c.weight N t Z j *
    inner ℝ (c.gP N (tauScale N) t (Z i) (Z j)) (forceDefect c.ω c.f t Z i)

/-- **Restriction to `𝒢` costs `o(1)` per omitted label** (A.S4.16; R4.4.16). -/
theorem restrict_good_cost :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∀ N : ℕ, 2 ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ → ∀ t ∈ Set.Icc (0 : ℝ) T,
    ∀ Z : Config N, ∀ K : ℝ, 0 ≤ K → c.ActiveBounds N t Z K → ∀ 𝒢 : Finset (Fin N),
      (∀ i ∈ 𝒢, c.weight N t Z i = 1) →
      |c.longSum N t Z - c.lastSum N t Z 𝒢| ≤
        2 * (𝒢ᶜ.card : ℝ) * ((K * D0Scale N * Mscale N) * (K * D0Scale N * tauScale N * Mscale N)) := by
  sorry

end CoulombCutoff
