module

public import CoulombCutoff.Short.S4Average.AssemblyDefs

/-!
# Assembly, clause 3: the exceptional set of `eq:fixed`

Realises "Combining `eq:pairs`, `eq:translation` and `eq:weights` gives `eq:fixed`" (rev4 L739-746;
node A.S4.23c, third clause of `averaging_core`): outside a measurable `G ⊆ ℝ × Config N` whose
time slices have `μ_t^{⊗N}`-measure `≤ e^{-Ap}`, `|P| ≤ δ p` and `|𝓡 - Q| ≤ C A p`. Route:
`pairs_bound` (eq:pairs), `DN_primitive_eq` and `time_change_rows` (eq:translation), `DN_weight_le`,
`DN_weight_eq_zero`, `long_sum_le` (only `O(p)` labels contribute: `goodSet_exists`),
`restrict_good_cost`, `last_sum_le`, `force_sq_sum_le`, the splitting `K_ε = K^τ + (K_ε - K^τ)`
(`UQ_add`); the exceptional sets are unions of finitely many `ParamExceptional` sets, made jointly
measurable in `(t, Z)`.

Main declaration: `fixed_bad_set`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Clause 3 of Proposition 3** (A.S4.23c): the exceptional set of `eq:fixed` for
`P = Pfixed`, `Q = Qfixed`; `C₂₃` depends only on `χ, ω, T, c', C, Ψ`, and `N₀` only on these
and `A, δ` (uniform over fitting contexts). -/
theorem fixed_bad_set :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ C₂₃ : ℝ, ∀ A : ℝ, 1 ≤ A → ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ,
      ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ → ∀ N : ℕ, N₀ ≤ N →
        ∃ G : Set (ℝ × Config N), MeasurableSet G ∧ ∀ t ∈ Set.Icc (0 : ℝ) T,
          FixedTimeBad c.ψ ω c.f (c.Pfixed N) (c.Qfixed N) C₂₃ A δ t ⊆ Prod.mk t ⁻¹' G ∧
          Measure.pi (fun _ : Fin N => vlasovMeasure c.f t) (Prod.mk t ⁻¹' G) ≤
            ENNReal.ofReal (Real.exp (-(A * pScale N))) := by
  sorry

end CoulombCutoff
