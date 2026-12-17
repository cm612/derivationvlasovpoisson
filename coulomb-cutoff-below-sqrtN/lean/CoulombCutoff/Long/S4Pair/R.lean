module

public import CoulombCutoff.Long.S4Pair.WeightDeriv

/-!
# rev3 §4.3: the long sum, the function `R` and the maximal set `𝒢` (node B.4.10)

Realises L1256-1272: in `P_0` the change from the full long sum `∑_{i<j} P^τ_{ij}` costs `≪ p` by
absolute row Bernstein, with row bound `≼ τ² + p/(Nε)` for both times; in the sum of `B^τ` the row
bound is `≼ τ + p/(Nτε) ≪ 1`.  `R` is `eq:R` (`PairEnv.Rlong`, defined in `Defs`); `𝒢` is chosen
"of maximal cardinality subject to the above row conditions, ties broken in a fixed order; this
choice is measurable and independent of `A` and of the colouring" (Q10, Q19).

Lean form: (i) `P0_sub_long_le` and `rows_abs_bound` are `PairFixedTime`; (ii)
`goodSet_maximal`: for every `σ` there is a function `𝒢(t, Z̃)` (independent of `A` and of any
colouring) returning an `IsMaximalRowGood` set, whose membership sets `{(t, Z̃) | i ∈ 𝒢(t, Z̃)}`
are measurable; (iii) `Rlong_nonneg`.
Differs from the paper: the fixed order for ties is not displayed (existence only, no choice
function in the statement); `Rlong` takes the vector `e`, the set `𝒢` and the constant `Cb` of `B`
as arguments.

Main declarations: `P0_sub_long_le`, `rows_abs_bound`, `goodSet_maximal`, `Rlong_nonneg`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- `|P_0 - ∑_{i<j} P^τ_{ij}| ≪ p` (rev3 L1256-1259; B.4.10). -/
def P0SubLongStatement : Prop :=
  PairFixedTime fun N _ c₁ _ _ CA e t Z =>
    |e.P0 N t Z - pairwiseSum (e.primP N (tauLong e.β e.κ N) t) Z| ≤
      CA * lScale N ^ (-c₁) * pLong e.β e.κ N

/-- rev3 L1256-1259 (B.4.10). Route: absolute row Bernstein. -/
theorem P0_sub_long_le : P0SubLongStatement := by
  sorry

/-- Absolute rows: `∑_j |P^l_{ij}| ≼ τ² + p/(Nε)` for `l ∈ {m, τ}` and
`∑_j |B^τ_{ij}| ≼ τ + p/(Nτε) ≪ 1` (rev3 L1259-1262; B.4.10).  The `≪ 1` is the bracket
itself: `τ + p/(Nτε) ≤ L^{-c₁}`, `c₁` chosen before `σ` (no `L^σ` on it, as printed; G19). -/
def RowsAbsStatement : Prop :=
  PairFixedTime fun N σ c₁ _ _ CA e t Z =>
    ∀ i, (∀ l : ℝ, (l = mLong e.β e.κ N ∨ l = tauLong e.β e.κ N) →
        ∑ j ∈ Finset.univ.erase i, (|e.primP N l t (Z i) (Z j)| + |e.primP N l t (Z j) (Z i)|) ≤
          CA * lScale N ^ σ * (tauLong e.β e.κ N ^ 2 +
            pLong e.β e.κ N / ((N : ℝ) * cutoffScale e.β N))) ∧
      ∑ j ∈ Finset.univ.erase i,
          (|e.primB N (tauLong e.β e.κ N) t (Z i) (Z j)| +
            |e.primB N (tauLong e.β e.κ N) t (Z j) (Z i)|) ≤
        CA * lScale N ^ σ * (tauLong e.β e.κ N +
          pLong e.β e.κ N / ((N : ℝ) * tauLong e.β e.κ N * cutoffScale e.β N)) ∧
      tauLong e.β e.κ N + pLong e.β e.κ N / ((N : ℝ) * tauLong e.β e.κ N * cutoffScale e.β N) ≤
        lScale N ^ (-c₁)

/-- rev3 L1259-1262 (B.4.10). Route: absolute row Bernstein, `eq:rowg`. -/
theorem rows_abs_bound : RowsAbsStatement := by
  sorry

/-- **The maximal set `𝒢`** (rev3 L1263-1272; B.4.10): an explicit function of `(t, Z̃)`
and `σ` only (so independent of `A` and of the colouring) returning a maximal row-good set,
with measurable membership. -/
def GoodSetMaximalStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
  PairSol ω T β c C₀ fin f φ N Kε → ∀ σ : ℝ, 0 < σ →
    ∃ 𝒢fun : ℝ → Config N → Finset (Fin N),
      (∀ t Z, IsMaximalRowGood ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩ N t Z σ
        (𝒢fun t Z)) ∧
      ∀ i, MeasurableSet {q : ℝ × Config N | i ∈ 𝒢fun q.1 q.2}

/-- rev3 L1268-1272 (B.4.10, Q10, Q19). Route: greedy by cardinality, ties in a fixed order. -/
theorem goodSet_maximal : GoodSetMaximalStatement := by
  sorry

/-- `R ≥ 0` (rev3 `eq:R`; B.4.10), for a constant `Cb ≥ 0` of `B`. -/
theorem Rlong_nonneg (e : PairEnv) {Cb : ℝ} (hCb : 0 ≤ Cb) (N : ℕ) (t : ℝ) (Zn : Config N)
    (ev : Fin N → Pos) (𝒢 : Finset (Fin N)) : 0 ≤ e.Rlong Cb N t Zn ev 𝒢 := by
  sorry

end CoulombCutoff
