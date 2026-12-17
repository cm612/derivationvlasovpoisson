module

public import CoulombCutoff.Long.S4Pair.PairTotal

/-!
# rev3 §4.3: visits and the weight `V` (`eq:visit`, node B.4.6)

Realises `eq:visit` (rev3 L1186-1193): a visit to radius `r ≲ τ` during `[0, τ]` implies
`H ≳ min(1, r_0²/r²)/⟨u⟩` (integrate over a time `c max(r_0, r)/⟨u⟩` about the visit), and
`N ‖V‖_{row,1} ≼ N τ r_0² + 1/A_* ≲ 1` (= rev4 A.S4.8, L577-585).  Also `N τ r_0² = 1`
(`r_0 = (Nτ)^{-1/2}`) and `A_* ≥ 1`, the printed `≲ 1`.

Lean form: `PairDet`; the visit is `∃ s ∈ [0, τ], |R_s| ≤ r` with `ε ≤ r ≤ 4τ` and `u = v - v'`
(the paper's "`r ≲ τ`"; `H ≳` is `⟨u⟩⁻¹ min(1, r_0²/r²) ≤ C H`).
Differs from the paper: the visit radius is a fixed multiple (here 1) of `r`; the row norm is in
both orientations (symmetric kernel).

Main declarations: `VisitLongStatement`, `visit_long`, `Nτr0sq_eq_one`.
-/

@[expose] public section

namespace CoulombCutoff

open scoped ENNReal

/-- **`eq:visit`** (rev3 L1186-1193; B.4.6); see the module docstring. -/
def VisitLongStatement : Prop :=
  PairDet fun N σ C e t =>
    (∀ z z' : Phase, ∀ r : ℝ, cutoffScale e.β N ≤ r → r ≤ 4 * tauLong e.β e.κ N →
      (∃ s ∈ Set.Icc (0 : ℝ) (tauLong e.β e.κ N), ‖e.ctx.relPos t s z z'‖ ≤ r) →
        min 1 (r0Long e.β e.κ N ^ 2 / r ^ 2) / angleBr (z.2 - z'.2) ≤
          C * e.Hvis N t z z') ∧
    ENNReal.ofReal N * rowNormQ 1 (e.mu t) (e.Vvis N t) ≤
      ENNReal.ofReal (C * lScale N ^ σ *
        (N * tauLong e.β e.κ N * r0Long e.β e.κ N ^ 2 + (AStarLong e.β e.κ N)⁻¹))

/-- rev3 `eq:visit` (L1186-1193; B.4.6). Route: = rev4 A.S4.8. -/
theorem visit_long : VisitLongStatement := by
  sorry

/-- `N τ r_0² = 1` and `A_* ≥ 1` (so `N τ r_0² + 1/A_* ≲ 1`, L1193). -/
theorem Nτr0sq_eq_one (β κ : ℝ) {N : ℕ} (hN : 1 ≤ N) (hκ : 0 < κ) :
    (N : ℝ) * tauLong β κ N * r0Long β κ N ^ 2 = 1 ∧ 1 ≤ AStarLong β κ N := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hL1 : 1 ≤ lScale N := by
    unfold lScale
    exact Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
  have hLpos : 0 < lScale N := lt_of_lt_of_le one_pos hL1
  refine ⟨?_, ?_⟩
  · have h0 : 0 < (N : ℝ) * tauLong β κ N :=
      mul_pos hNpos (Real.rpow_pos_of_pos hLpos _)
    unfold r0Long
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
    norm_num
    exact Real.rpow_neg_one _ ▸ mul_inv_cancel₀ h0.ne'
  · unfold AStarLong
    exact Real.one_le_rpow hL1 (by positivity)

end CoulombCutoff
