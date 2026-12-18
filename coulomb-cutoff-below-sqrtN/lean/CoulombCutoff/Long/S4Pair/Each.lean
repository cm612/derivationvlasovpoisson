module

public import CoulombCutoff.Long.S4Pair.Res
public import CoulombCutoff.Long.S4Pair.EachAux

/-!
# rev3 §4.1: bounds on `e_i` and `R^*_i` (`eq:each`, node B.4.2)

Realises the bound `max_i |e_i| ≼ M_1` (L1102-1104) and `eq:each` (L1105-1110): with
`q_i = 1 + B_i/m`, `|e_i| ≲_A q_i` and `|R^*_i| ≲_A ∑_{k≠i} J_{ik}(q_i + q_k)`, valid with
parameter `A` on `eq:occ`.  The inputs are `eq:rowsB` (B.3.4) and the absolute row and column
sums of `Y` being `O_A(1)` (Bernstein since `p/(N m²) ≪ 1`), which are themselves exceptional
events absorbed in the parameter `A`.

Lean form: `PairFixedTimeShift` (the §3 objects at the new variables: `B_i = bRow`, `J_{ik} =
jPair` with constant `Cb`, `d_{ik} = dPair`, `d_i = velocityShift`); `ev` is any vector solving
`eq:res` (the equation is implicit in `e`).  `≲_A` is `≤ CA`; the `≼` loss `L^σ` appears only in
`max |e_i| ≼ M_1`.
Differs from the paper: `≲_A` carries no logarithmic loss (as printed).
Proved in `EachAux.lean` (`each_bounds_core`), which imports `ActiveAux.lean` for `Y_rows_long`.

Main declarations: `EachStatement`, `ei_row_bounds`.
-/

@[expose] public section

namespace CoulombCutoff

/-- **`eq:each`** and `max_i |e_i| ≼ M_1` (rev3 L1102-1110; B.4.2). -/
def EachStatement : Prop :=
  PairFixedTimeShift fun N σ _ Cb _ _ CA e t Zn =>
    ∀ ev : Fin N → Pos, e.ResidualEq N t Zn ev →
      (∀ i, ‖ev i‖ ≤ CA * lScale N ^ σ * M1Long e.β N) ∧
      (∀ i, ‖ev i‖ ≤ CA * e.qLab Cb N t Zn i) ∧
      (∀ i, ‖e.Rstar N t Zn ev i‖ ≤
        CA * ∑ k ∈ Finset.univ.erase i,
          e.Jik Cb N t (Zn i) (Zn k) * (e.qLab Cb N t Zn i + e.qLab Cb N t Zn k))

/-- rev3 `eq:each` (L1102-1110; B.4.2). Route: `eq:res`, `eq:rowsB`, `shift_domination`,
Bernstein (`Y_rows_long`); the proof is `each_bounds_core` (`EachAux.lean`): take the maximum
in `eq:res`, then substitute in each row using `J_i ≲ m B_i/ε`. -/
theorem ei_row_bounds : EachStatement := each_bounds_core

end CoulombCutoff
