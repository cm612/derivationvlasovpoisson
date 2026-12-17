module

public import CoulombCutoff.Long.S4Pair.FixedCoreDefs
public import CoulombCutoff.Long.S4Pair.R
public import CoulombCutoff.Long.S4Pair.Res
public import CoulombCutoff.Long.S3Shift.RowsB

/-!
# The fixed-time clause of Proposition 5: the good set in the new variables (node B.2.1)

Step (b) of the proof of `eq:fixed` (rev3 L1086-1087: "proved for independent variables, then
applied to `Z̃`"; node B.2.1): with parameter `A` on `eq:occ`, the new variables `Z̃` satisfy all
the fixed-time estimates collected in `PairEnv.NewGood` outside a set of `μ_t^{⊗N}`-measure
`≤ e^{-Ap}`.  The pieces are `P0_sub_long_le`, `rows_abs_bound` (B.4.10), `pairtotal_bound`
(B.4.5), `taylor_remainder_bound`, `Bi_ei_small`, `replace_bound` (B.4.11), `dot_weight_long`
(B.4.9), `active_and_omission_long` (B.4.8), `position_common_label`, `common_label_long`
(B.4.12), `conditional_second_moment` (B.4.13) and `rowsB_bound` (B.3.4, for `J_i ≤ 1/4`), each
with parameter `A + 1`; the union of the thirteen exceptional sets has measure
`≤ 13 e^{-(A+1)p} ≤ e^{-Ap}` for `N ≥ N₀`.

Differs from the paper: none; the exponent `c` is the minimum of the `≪` exponents of the
pieces (each chosen before `Cb`, `σ` and `A`), `K` the maximum of their constants `C_A`, and
`CU = 2|C|` for the constant `C` of `eq:pairtotal`, so that `C (A + 1) ≤ CU A`.

Main declarations: `fixedCore_newGood`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set

/-- **The good set in the new variables** (rev3 L1086-1446; B.2.1 (b)); see the module docstring.
Risk M (bookkeeping of thirteen exceptional sets). -/
theorem fixedCore_newGood :
    ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
    ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ Cb : ℝ, 0 < Cb → ∀ σ : ℝ, 0 < σ → ∃ CU : ℝ, 0 ≤ CU ∧
    ∀ A : ℝ, 1 ≤ A → ∀ C₁ C₂ : ℝ, ∃ K : ℝ, 0 ≤ K ∧ ∃ N₀ : ℕ,
      ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
      PairSol ω T β c C₀ fin f φ N Kε → N₀ ≤ N →
      ∀ e : PairEnv, e = ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩ →
      ∀ t ∈ Icc (0 : ℝ) T,
        Measure.pi (fun _ : Fin N => vlasovMeasure e.g t)
            {Zn | OccupationCondition β C₁ C₂ Zn ∧ ¬ e.NewGood N t Zn Cb σ K c₂ (CU * A)} ≤
          ENNReal.ofReal (Real.exp (-(A * pLong β κ N))) := by
  sorry

end CoulombCutoff
