module

public import CoulombCutoff.Long.S4Pair.CommonLabel

/-!
# rev3 §4.6: a conditional second moment (`eq:colours`, `eq:a`, node B.4.13)

Realises L1364-1446.  Colour the labels with three colours; with classes `I, J, K'` (restricted to
`𝒢`) put `X_j = ∑_{i∈I} D(z_i, z_j)·a_i`, `a_i = ∑_{k∈K'} B'(z_i, z_k)`, for
`(D, B') = (h^τ, d)` (positions) or `(g^τ, C)` (velocities).  Claims: coefficient bounds
(`eq:a`): positions `max|a_i| ≼ m M_1`, `∑|a_i|² ≤ 1`; velocities `max|a_i| ≼ D_0 A_*`,
`∑|a_i|² ≼ 1/m`; and `|∑_{j∈J} X_j| ≤ p L^{-κ/4}`, for all colourings but a fraction `≤ N^{-20}`,
outside an exception of probability `e^{-Ap}` (this includes the union over the
`exp(O_A(p log N))` prescribed omissions, made inside the proof; the maximal `𝒢` is never
conditioned on).  Averaging over the `1/27` of colourings that give each ordered triple its
prescribed colours then proves `eq:fixed` (done in B.2.1).  (= rev4 A.S4.19-21.)

Lean form: colourings `ξ : Fin N → Fin 3`, classes `colourClass3`; `PairFixedTimeShift` with the
bad fraction counted exactly (`card ≤ 3^N N^{-20}`); `d_{ik} = dPair` and `C_{ik} = Y_{ik} + A_{ik}`
are the §3 objects at the new variables.
Differs from the paper: `D(z_i, z_j)` is the label array `h^τ_{ij}`, `g^τ_{ij}` (first variable
`z_i`); the sums are restricted to `𝒢` instead of "after omission of `𝒢ᶜ`" (same).

Main declarations: `colourClass3`, `colourSumX`, `SecondMomentStatement`,
`conditional_second_moment`.
-/

@[expose] public section

namespace CoulombCutoff

/-- The colour class `c` of a 3-colouring, intersected with `𝒢`. -/
def colourClass3 {N : ℕ} (ξ : Fin N → Fin 3) (𝒢 : Finset (Fin N)) (c : Fin 3) : Finset (Fin N) :=
  𝒢.filter (fun i => ξ i = c)

/-- `a_i = ∑_{k∈K'} B'(z_i, z_k)` (`eq:colours`). -/
noncomputable def colourA {N : ℕ} (B' : Fin N → Fin N → Pos) (K' : Finset (Fin N)) (i : Fin N) :
    Pos :=
  ∑ k ∈ K', B' i k

/-- `∑_{j∈J} X_j`, `X_j = ∑_{i∈I} D(z_i, z_j)·a_i` (`eq:colours`). -/
noncomputable def colourSumX {N : ℕ} (D B' : Fin N → Fin N → Pos) (I J K' : Finset (Fin N)) : ℝ :=
  ∑ j ∈ J, ∑ i ∈ I, inner ℝ (D i j) (colourA B' K' i)

/-- **Conditional second moment** (rev3 L1364-1446; B.4.13); see the module docstring. -/
def SecondMomentStatement : Prop :=
  PairFixedTimeShift fun N σ _ _ _ _ CA e t Zn =>
    ∀ ev : Fin N → Pos, e.ResidualEq N t Zn ev →
    ∀ 𝒢 : Finset (Fin N), IsMaximalRowGood e N t Zn σ 𝒢 →
      (((Finset.univ : Finset (Fin N → Fin 3)).filter (fun ξ =>
        ¬ ((∀ i, ‖colourA (fun i k => e.dik N t (Zn i) (Zn k)) (colourClass3 ξ 𝒢 2) i‖ ≤
              CA * lScale N ^ σ * (mLong e.β e.κ N * M1Long e.β N)) ∧
          ∑ i ∈ colourClass3 ξ 𝒢 0,
              ‖colourA (fun i k => e.dik N t (Zn i) (Zn k)) (colourClass3 ξ 𝒢 2) i‖ ^ 2 ≤ 1 ∧
          (∀ i ∈ colourClass3 ξ 𝒢 0, ‖colourA (fun i k => e.Cik N t Zn i k)
              (colourClass3 ξ 𝒢 2) i‖ ≤
            CA * lScale N ^ σ * (D0Long e.κ N * AStarLong e.β e.κ N)) ∧
          ∑ i ∈ colourClass3 ξ 𝒢 0, ‖colourA (fun i k => e.Cik N t Zn i k)
              (colourClass3 ξ 𝒢 2) i‖ ^ 2 ≤ CA * lScale N ^ σ / mLong e.β e.κ N ∧
          |colourSumX (fun i j => e.hP N (tauLong e.β e.κ N) t (Zn i) (Zn j))
              (fun i k => e.dik N t (Zn i) (Zn k)) (colourClass3 ξ 𝒢 0) (colourClass3 ξ 𝒢 1)
              (colourClass3 ξ 𝒢 2)| ≤ pLong e.β e.κ N * lScale N ^ (-(e.κ / 4)) ∧
          |colourSumX (fun i j => e.gP N (tauLong e.β e.κ N) t (Zn i) (Zn j))
              (fun i k => e.Cik N t Zn i k) (colourClass3 ξ 𝒢 0) (colourClass3 ξ 𝒢 1)
              (colourClass3 ξ 𝒢 2)| ≤ pLong e.β e.κ N * lScale N ^ (-(e.κ / 4))))).card : ℝ) ≤
        (3 : ℝ) ^ N * (N : ℝ) ^ (-(20 : ℝ))

/-- rev3 L1364-1446 (B.4.13). Route: conditional independence, `eq:mgf`, Fubini and Markov over
colourings (= rev4 A.S4.19-21). -/
theorem conditional_second_moment : SecondMomentStatement := by
  sorry

end CoulombCutoff
