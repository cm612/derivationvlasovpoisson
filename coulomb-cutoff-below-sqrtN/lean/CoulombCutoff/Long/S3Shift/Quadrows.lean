module

public import CoulombCutoff.Long.S3Shift.Bj
public import CoulombCutoff.Long.S3Shift.RowsB
public import CoulombCutoff.Long.S2Law.Disjoint

/-!
# Quadratic row sums: `eq:quadrows` (rev3 §3.2)

Realises `eq:quadrows` of rev3 (L992-998, R3.3.6; node B.3.6): on `eq:occ`, with parameter `A`,
`∑_i b_i² ≪ p` and `∑_i B_i² ≤ 1`, `b_i = ∑_k b_{ik}`, `b_{ik} = B_{ik} + J_{ik}`. Route: the
expectations are `≾ N m⁴ + m³/ε² ≪ p` (resp. `≾ N m⁴ + m ≪ 1`), the incident sums are controlled
by `eq:rowsB` (`≲ max_i b_i² ≪ 1`, resp. `≾ (m M_1)² ≪ 1/p`), then Lemma 10
(`disjoint_corollary`, B.2.4).

Lean form: as `rowsB_bound`: `≪` is `≤ L^{-c₀}` with `c₀ > 0` chosen first, `Cb > 0` arbitrary,
`N ≥ N₀(A, C₁, C₂, …)`, the exceptional set `{occ ∧ ¬ (…)}` has `μ_t^{⊗N}`-outer measure
`≤ e^{-A p}`. The rows are the enlarged ones, `B^{enl}_i, J^{enl}_i` (support `|R| ≤ 8m`; rev3 L959
"the same estimates with any fixed enlargement of the support", used at L1033-1034 to control
the rows at the new points; orchestrator change, DEVLOG); they dominate `B_i, J_i`.
Differs from the paper: `∑ B_i² ≤ 1` is the bound with constant exactly `1` (true
for large `N` since the quantity is `≪ 1`); D3.

Main declarations: `quadrows_bound`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **`eq:quadrows`** (rev3 L992-998, R3.3.6; B.3.6). -/
theorem quadrows_bound :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ Cb : ℝ, 0 < Cb →
    ∀ C₁ C₂ : ℝ, 0 < C₁ → ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ A : ℝ, 1 ≤ A → ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T,
      ParamExceptionalAt A (pLong β κ N) N (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
        {Z : Config N | OccupationCondition β C₁ C₂ Z ∧
          ¬ ((∑ i, ((shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).bRowEnl Cb
                (cutoffScale β N) (mLong β κ N) t Z i +
              (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).jRowEnl Cb
                (cutoffScale β N) (mLong β κ N) t Z i) ^ 2 ≤
              lScale N ^ (-c₀) * pLong β κ N) ∧
            ∑ i, (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).bRowEnl Cb
                (cutoffScale β N) (mLong β κ N) t Z i ^ 2 ≤ 1)} := by
  sorry

end CoulombCutoff
