module

public import CoulombCutoff.Short.S4Average.Good
public import CoulombCutoff.Short.S4Average.TwoPartnersAux

/-!
# Two partners: the conditional second moment

Realises rev4 L698-712 (node A.S4.19; R4.4.17b; Q11): after 2-colouring, keep `i, k ∈ I`, `j ∈ J`;
`X_j = ∑_{i∈I∩𝒢} g(z_i, z_j) · a_i`, `a_i = ∑_{k∈I} C_{ik}`.  Given the variables in `I`, the `X_j`
are independent and centred (`g` is centred in the second variable); by symmetry of `Γ`, for a
*prescribed* `𝒢`,
`∑_{j∈J∩𝒢} E_{z_j} |X_j|² ≤ ∑_{i,i'∈I∩𝒢} Γ(z_i, z_{i'}) |a_i| |a_{i'}| ≲ D₀ τ³ M/ε = N^{0.135}`.
Lean form: the deterministic part, in the constants of the hypotheses.  For points `Z` with
`∑_{i∈I} |a_i|² ≤ S` (the consequence of `eq:force`, A.S3.6) and the row bound
`∑_{i'∈I∩𝒢} Γ(z_i, z_{i'}) ≤ B` for `i ∈ I ∩ 𝒢` (from `eq:good`, restricted to `I ∩ 𝒢`):
`N ∫ X(z)² dμ_t(z) ≤ B S`; since `|J ∩ 𝒢| ≤ N` and the `j`-th term `E_{z_j}|X_j|² = ∫ X² dμ_t`
does not depend on `j`, this is the bound `∑_{j∈J∩𝒢} E_{z_j}|X_j|² ≤ B S` of the paper.
(`N ∫ X² ≤ ∑ Γ|a||a'|` is the Cauchy–Schwarz/Fubini step with `Γ = N ∫ |g||g|`.)
Differs from the paper: the numerical conclusion `N^{0.135}` is `B S ≤ C D₀τ³M/ε` in
`averaging_exponent_inequalities`; the centring of `X_j` is the first conjunct.

Main declaration: `two_partner_second_moment`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Conditional second moment of `X`** (A.S4.19; R4.4.17b; Q11). The hypothesis `0 ≤ B` was
added in Phase 3 (DEVLOG): without it the statement fails when `I ∩ 𝒢 = ∅` and `B < 0 < S`. -/
theorem two_partner_second_moment :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ → ∀ t ∈ Set.Icc (0 : ℝ) T,
    ∀ (Z : Config N) (I 𝒢 : Finset (Fin N)) (S B : ℝ), 0 ≤ B →
      (∑ i ∈ I, ‖c.aVec N t Z I i‖ ^ 2 ≤ S) →
      (∀ i ∈ I ∩ 𝒢, ∑ i' ∈ I ∩ 𝒢, c.Gamma N t (Z i) (Z i') ≤ B) →
      (∫ z, c.Xfun N t Z I 𝒢 z ∂(vlasovMeasure c.f t) = 0) ∧
      ((N : ℝ) * ∫ z, c.Xfun N t Z I 𝒢 z ^ 2 ∂(vlasovMeasure c.f t) ≤ B * S) :=
  two_partner_second_moment_of_nonneg

end CoulombCutoff
