module

public import CoulombCutoff.Long.S3Shift.Defs
public import CoulombCutoff.Long.S2Law.Parameters
public import CoulombCutoff.Infra.Probability.BernsteinRow

/-!
# Row bounds for `B` and `J`: `eq:rowsB` (rev3 §3.2)

Realises `eq:rowsB` of rev3 (L962-981, R3.3.4; node B.3.4): on `eq:occ`, with parameter `A`,
`max_i B_i ≾ m M_1` and `max_i J_i ≾ m² M_1/ε ≪ 1`. Route: `B_{ik}/m ≲ min(M, 1/(N m ε |u|))`
(`eq:projection`, dyadic summation), Bernstein (`bernstein_row_conditional`, A.I6.2) for `|u| > 1`,
binomial tails and `N m³ ≪ 1` for `|u| ≤ 1`, `eq:occ` up to speed `L^{-5}`, dyadic speeds with
`min(p, N η³ r³)/r ≤ p^{2/3} (N η³)^{1/3}`, and the exponent arithmetic of B.2.11.

Lean form: `μ = μ_t = g_t dz`, `t ∈ [0, T]`, `m = mLong`, `ε = cutoffScale`, `M_1 = M1Long`,
`p = pLong`; `≾` is `C_σ L^σ` for each `σ > 0` (D16); `≪ 1` is `≤ L^{-c₀}` with `c₀ > 0` fixed first
(from `largecost_inequalities`); "with parameter `A` on `eq:occ`" is: the set of configurations
satisfying `OccupationCondition β C₁ C₂` (any fixed occupation constants) but violating the
conclusions is `ParamExceptionalAt A p N μ`; `N ≥ N₀(A, σ, C₁, C₂, …)`. The constant `Cb > 0` of
`B, J` is arbitrary (`shift_domination` fixes a suitable one); `B, J` do not involve `K_ε`.
The last conjunct is the same bound for the enlarged majorant `B^+` ("we use the same estimates
with any fixed enlargement of the support", L957-958), needed in B.3.7.
Differs from the paper: the paper states the bounds with "`≾`" without naming the
`σ`-dependence of `N₀` (taken as above); D3 (outer measure).

Main declarations: `rowsB_bound`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **`eq:rowsB`** (rev3 L962-981, R3.3.4; B.3.4). -/
theorem rowsB_bound :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ Cb : ℝ, 0 < Cb →
    ∀ C₁ C₂ : ℝ, ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ σ : ℝ, 0 < σ → ∀ A : ℝ, 1 ≤ A → ∃ Cσ : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T,
      ParamExceptionalAt A (pLong β κ N) N (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
        {Z : Config N | OccupationCondition β C₁ C₂ Z ∧
          ¬ ((∀ i, (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).bRow Cb
                (cutoffScale β N) (mLong β κ N) t Z i ≤
              Cσ * lScale N ^ σ * (mLong β κ N * M1Long β N)) ∧
            (∀ i, (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).jRow Cb
                (cutoffScale β N) (mLong β κ N) t Z i ≤
              Cσ * lScale N ^ σ * (mLong β κ N ^ 2 * M1Long β N / cutoffScale β N)) ∧
            (∀ i, (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).jRow Cb
                (cutoffScale β N) (mLong β κ N) t Z i ≤ lScale N ^ (-c₀)) ∧
            (∀ i, (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).bPlusRow Cb
                (cutoffScale β N) (mLong β κ N) t Z i ≤
              Cσ * lScale N ^ σ * (mLong β κ N * M1Long β N)))} := by
  sorry

end CoulombCutoff
