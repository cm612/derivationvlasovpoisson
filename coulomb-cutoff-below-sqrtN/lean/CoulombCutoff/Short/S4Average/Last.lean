module

public import CoulombCutoff.Short.S4Average.Colouring
public import CoulombCutoff.Short.S4Average.CommonLabel

/-!
# The last sum: `eq:last`

Realises `eq:last` (rev4 (4.10), L664-666, proved in L667-737; node A.S4.22; R4.4.17):
`|∑_{i,j∈𝒢} ∑_{k≠i} g_{ij} · C_{ik}| = o(p)`, by cases `j = k` (`common_label_bound`, A.S4.17) and
`j ≠ k` (colouring: each distinct triple `(i,j,k)` is kept, with `i,k ∈ I`, `j ∈ J`, with
probability `1/8`, so the triple sum is `8 E_ξ ∑_{j∈J∩𝒢} X_j`; failing colourings contribute
`N^{-10}` times a polynomial deterministic bound; the others `≤ p N^{-0.001}`; A.S4.20-21).
Lean form: `lastSum_eq_diag_add_triple` (the split, deterministic) and `last_sum_le`: with
`𝒢 = goodSet K Z`, `K = C₀ (log N)^{κ₀}`, outside a set of parameter `A`, on the event
`ActiveBounds K ∧ IsGoodFor K 𝒢`, `|lastSum| ≤ δ p`, for every `δ > 0` (`N₀` depends on `A, δ`).
Differs from the paper: `i ≠ j` is imposed in the sums (the diagonal `g_{ii}` does not occur in the
pair sum `∑_{i<j}`); events are written explicitly.

Main declarations: `lastSum_eq_diag_add_triple`, `last_sum_le`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- `∑_{k≠i} = (k = j) + (k ∉ {i, j})` (A.S4.22), for `j ≠ i`. -/
theorem lastSum_eq_diag_add_triple (c : AvgCtx) (N : ℕ) (t : ℝ) (Z : Config N)
    (𝒢 : Finset (Fin N)) :
    c.lastSum N t Z 𝒢 = c.lastSumDiag N t Z 𝒢 + c.lastSumTriple N t Z 𝒢 := by
  unfold AvgCtx.lastSum lastSumOf AvgCtx.lastSumDiag AvgCtx.lastSumTriple
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  exact (Finset.add_sum_erase _ _
    (Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase hj, Finset.mem_univ j⟩)).symm

/-- **`eq:last`** (A.S4.22; R4.4.17). -/
theorem last_sum_le :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∀ C₀ κ₀ : ℝ, ∀ A : ℝ, 1 ≤ A → ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ → ∀ t ∈ Set.Icc (0 : ℝ) T,
      ParamExceptional A N (vlasovMeasure c.f t)
        {Z | c.ActiveBounds N t Z (C₀ * Real.log N ^ κ₀) ∧
          c.IsGoodFor N t Z (C₀ * Real.log N ^ κ₀) (c.goodSet N t (C₀ * Real.log N ^ κ₀) Z) ∧
          δ * pScale N <
            |c.lastSum N t Z (c.goodSet N t (C₀ * Real.log N ^ κ₀) Z)|} := by
  sorry

end CoulombCutoff
