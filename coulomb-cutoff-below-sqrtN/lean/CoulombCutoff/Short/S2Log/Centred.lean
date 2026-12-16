module

public import CoulombCutoff.Short.S2Log.Score
public import CoulombCutoff.Short.S2Log.Centring
public import CoulombCutoff.Short.S2Log.FieldError

/-!
# The centred form of the derivative (`eq:centred`)

Realises `eq:centred` (rev4 (2.3), R4.2.4), node A.S2.6: `λ̇ = 𝓡 + O(1)` with
`𝓡 = -(1/N) ∑_{i<j} U^{K_ε}_t(z_i, z_j)`.

Lean form: a deterministic statement for *every* configuration `Z` (the paper's "each
projection occurs `N - 1` times and `‖E_t - K_ε * ρ_t‖_∞ ≲ ε²`, `N ε² ≤ 1`"): the right-hand
side of `eq:score`, `-∑ ψ_t(z_i) · ΔF_i`, differs from `Rcal (∇_v log f) ...` by at most `C₁`,
with `C₁` depending only on `ω, c', C` (the bounds of `eq:bounds`).  Sign: `+𝓡`, as in the
paper (the sign differs in Remark 7, Q3).
-/

@[expose] public section

namespace CoulombCutoff

/-- rev4 `eq:centred` (R4.2.4; A.S2.6): `|-∑_i ψ_t(z_i) · ΔF_i - 𝓡(t, Z)| ≤ C₁` for every
`Z ∈ Config N`, `N ≥ 2`, when `VPBounds ω f t c' C` holds. -/
theorem score_defect_sub_Rcal_le :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ c' > 0, ∀ C : ℝ, ∃ C₁ : ℝ, ∀ (f : ℝ → Phase → ℝ) (t : ℝ),
      VPBounds ω f t c' C → ∀ N : ℕ, 2 ≤ N → ∀ Z : Config N,
        |-(∑ i, inner ℝ (score f t (Z i)) (forceDefect ω f t Z i)) -
            Rcal (score f) ω f N t Z| ≤ C₁ := by
  sorry

end CoulombCutoff
