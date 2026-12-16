module

public import CoulombCutoff.Short.S4Average.Hdef

/-!
# The weights and the function `P`

Realises `eq:weights` (rev4 (4.7), L590-593; node A.S4.9; R4.4.9): `w_i := χ(D₀⁻¹ ∑_{k≠i} H_{ik})`
and `P := ∑_{i<j} (w_i w_j P^τ_{ij} + (1 - w_i w_j) P^m_{ij})`, `D₀ = N^{1/200}`.
Lean form: `AvgCtx.weight`, `AvgCtx.Pfixed` (the function `P` of Proposition 3, built from the
context); `H_{ik} = AvgCtx.Hvisit N t (Z i) (Z k)`.  Elementary facts: `0 ≤ w_i ≤ 1`
(`weight_mem_Icc`, the main result of this file) and `w_i = 1` when the row sum is `≤ D₀`
(`weight_eq_one`).
Differs from the paper: none.

Main declarations: `AvgCtx.rowH`, `AvgCtx.weight`, `AvgCtx.Pfixed`, `weight_mem_Icc`,
`weight_eq_one`.
-/

@[expose] public section

namespace CoulombCutoff

/-- The row sum `∑_{k≠i} H_{ik}` (A.S4.9). -/
noncomputable def AvgCtx.rowH (c : AvgCtx) (N : ℕ) (t : ℝ) (Z : Config N) (i : Fin N) : ℝ :=
  ∑ k ∈ Finset.univ.erase i, c.Hvisit N t (Z i) (Z k)

/-- The weight `w_i = χ(D₀⁻¹ ∑_{k≠i} H_{ik})` (`eq:weights`; A.S4.9). -/
noncomputable def AvgCtx.weight (c : AvgCtx) (N : ℕ) (t : ℝ) (Z : Config N) (i : Fin N) : ℝ :=
  c.χ ((D0Scale N)⁻¹ * c.rowH N t Z i)

/-- The function `P = ∑_{i<j} (w_i w_j P^τ_{ij} + (1 - w_i w_j) P^m_{ij})`
(`eq:weights`; A.S4.9). -/
noncomputable def AvgCtx.Pfixed (c : AvgCtx) (N : ℕ) (t : ℝ) (Z : Config N) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Ioi i,
    (c.weight N t Z i * c.weight N t Z j * c.primP N (tauScale N) t (Z i) (Z j) +
      (1 - c.weight N t Z i * c.weight N t Z j) * c.primP N (mScale N) t (Z i) (Z j))

/-- `0 ≤ w_i ≤ 1` (A.S4.9), for a cut-off profile with `0 ≤ χ ≤ 1`, which follows from
`IsCutoffProfile` (non-increasing, `1` on `(-∞,1]`, `0` on `[2,∞)`). -/
theorem weight_mem_Icc {c : AvgCtx} (hχ : IsCutoffProfile c.χ) (N : ℕ) (t : ℝ) (Z : Config N)
    (i : Fin N) : 0 ≤ c.weight N t Z i ∧ c.weight N t Z i ≤ 1 := by
  sorry

/-- If `∑_{k≠i} H_{ik} ≤ D₀` then `w_i = 1` (A.S4.9; used for `eq:good`). -/
theorem weight_eq_one {c : AvgCtx} (hχ : IsCutoffProfile c.χ) {N : ℕ} (hN : 1 ≤ N) (t : ℝ)
    (Z : Config N) (i : Fin N) (h : c.rowH N t Z i ≤ D0Scale N) : c.weight N t Z i = 1 := by
  sorry

end CoulombCutoff
