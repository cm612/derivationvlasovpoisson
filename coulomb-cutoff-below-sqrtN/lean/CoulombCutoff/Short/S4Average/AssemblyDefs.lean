module

public import CoulombCutoff.Short.S4Average.Translation
public import CoulombCutoff.Short.S4Average.Pairs
public import CoulombCutoff.Short.S4Average.TimeChange
public import CoulombCutoff.Short.S4Average.WeightDeriv
public import CoulombCutoff.Short.S4Average.LongSum
public import CoulombCutoff.Short.S4Average.Restrict
public import CoulombCutoff.Short.S4Average.Last
public import CoulombCutoff.Short.S4Average.Exponents
public import CoulombCutoff.Short.S4Average.Visits
public import CoulombCutoff.Short.S4Average.Caps
public import CoulombCutoff.Short.S4Average.Rows
public import CoulombCutoff.Short.S4Average.VisitH
public import CoulombCutoff.Short.S4Average.Weights

/-!
# Assembly: the explicit derivative `Q` of Proposition 3

Definitions of the last paragraph of §4 (rev4 L739-746; node A.S4.23; REVIEW_FINDINGS F31), moved
out of `Assembly.lean` so that the three clauses of `averaging_core` can be proved in separate
files (`AssemblyPoly`, `AssemblyFlow`, `AssemblyBad`).

Main declarations: `AvgCtx.Dpair`, `DNop`, `AvgCtx.Qfixed`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The explicit pair derivative `D^l_{ij} = -U_{ij}/N + B^l_{ij} + g^l_{ij}·ΔF_i + g^l_{ji}·ΔF_j`
(right-hand side of `eq:translation`; A.S4.2, A.S4.23). -/
noncomputable def AvgCtx.Dpair (c : AvgCtx) (N : ℕ) (l t : ℝ) (Z : Config N) (i j : Fin N) : ℝ :=
  -(c.Ukernel (c.Ktau N) t (Z i) (Z j)) / N + c.primB N l t (Z i) (Z j)
    + inner ℝ (c.gP N l t (Z i) (Z j)) (forceDefect c.ω c.f t Z i)
    + inner ℝ (c.gP N l t (Z j) (Z i)) (forceDefect c.ω c.f t Z j)

/-- The derivative `𝔇_N P (t, Z) = (∂_t + ∑_i v_i·∇_{x_i} + F_i·∇_{v_i}) P` of a function of
`(t, Z)` along the vector field of the particle system `K_ε` (`particleField`), as an explicit
`fderiv` (independent of any flow; A.S2.3, D7). -/
noncomputable def DNop (ω : ℝ) {N : ℕ} (P : ℝ → Config N → ℝ) (t : ℝ) (Z : Config N) : ℝ :=
  fderiv ℝ (fun q : ℝ × Config N => P q.1 q.2) (t, Z)
    (1, particleField (maxCutoffKernel ω (shortCutoff N)) Z)

/-- **The function `Q` of Proposition 3** (REVIEW_FINDINGS F31; notes/prop_fixed_statement.md):
`Q = ∑_{i<j} [w_i w_j D^τ_{ij} + (1 - w_i w_j) D^m_{ij} + 𝔇_N(w_i w_j) (P^τ_{ij} - P^m_{ij})]`,
the explicit derivative of `Pfixed` along the flow (`eq:translation`, `eq:weights`).
`𝔇_N(w_i w_j)` is written by the product rule, `𝔇_N w_i · w_j + w_i · 𝔇_N w_j`, each `𝔇_N w_k`
the Fréchet `DNop` (the paper treats the weights as smooth; here they are locally Lipschitz,
differentiable a.e., and the product form needs no joint differentiability; DEVLOG 2026-12-17). -/
noncomputable def AvgCtx.Qfixed (c : AvgCtx) (N : ℕ) (t : ℝ) (Z : Config N) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Ioi i,
    (c.weight N t Z i * c.weight N t Z j * c.Dpair N (tauScale N) t Z i j +
      (1 - c.weight N t Z i * c.weight N t Z j) * c.Dpair N (mScale N) t Z i j +
      (DNop c.ω (fun s Y => c.weight N s Y i) t Z * c.weight N t Z j +
        c.weight N t Z i * DNop c.ω (fun s Y => c.weight N s Y j) t Z) *
        (c.primP N (tauScale N) t (Z i) (Z j) - c.primP N (mScale N) t (Z i) (Z j)))

end CoulombCutoff
