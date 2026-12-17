module

public import CoulombCutoff.Long.S4Pair.Cap

/-!
# rev3 §4.2: row norms of the primitives (`eq:rowg`, node B.4.4)

Realises `eq:rowg` (rev3 L1143-1151): for `l ∈ {τ, m}` (printed `l = τ, m`)
`N ‖|P^l| + l|B^l| + |g^l|‖_{row,1} ≼ l τ`, `N ‖h^l‖_{row,1} ≼ l`,
`N² ‖|P^l| + l|B^l|‖²_{row,2} ≼ l`, obtained by spatial integration of `eq:cap` (with `eq:two`).

Lean form: `PairDet` (deterministic kernel bounds, uniform in `t ∈ [0, T]`), `‖·‖_{row,q}` is
`rowNormQ q μ_t` with `μ_t = g_t dz`, in both orientations (L804-805); bounds are in `ℝ≥0∞`.
Differs from the paper: none besides the explicit `L^σ` for `≼`.

Main declarations: `RowgStatement`, `rowg_bound`.
-/

@[expose] public section

namespace CoulombCutoff

open scoped ENNReal

/-- **`eq:rowg`** (rev3 L1143-1151; B.4.4); see the module docstring. -/
def RowgStatement : Prop :=
  PairDet fun N σ C e t =>
    ∀ l : ℝ, (l = mLong e.β e.κ N ∨ l = tauLong e.β e.κ N) →
      ENNReal.ofReal N * rowNormQ 1 (e.mu t) (fun z z' =>
        |e.primP N l t z z'| + l * |e.primB N l t z z'| + ‖e.gP N l t z z'‖) ≤
          ENNReal.ofReal (C * lScale N ^ σ * (l * tauLong e.β e.κ N)) ∧
      ENNReal.ofReal N * rowNormQ 1 (e.mu t) (fun z z' => ‖e.hP N l t z z'‖) ≤
          ENNReal.ofReal (C * lScale N ^ σ * l) ∧
      ENNReal.ofReal (N : ℝ) ^ 2 * rowNormQ 2 (e.mu t) (fun z z' =>
        |e.primP N l t z z'| + l * |e.primB N l t z z'|) ^ 2 ≤
          ENNReal.ofReal (C * lScale N ^ σ * l)

/-- rev3 `eq:rowg` (L1143-1151; B.4.4). Route: integrate `eq:cap` over dyadic shells. -/
theorem rowg_bound : RowgStatement := by
  sorry

end CoulombCutoff
