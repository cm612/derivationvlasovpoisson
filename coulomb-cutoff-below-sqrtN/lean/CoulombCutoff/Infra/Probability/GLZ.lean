module

public import CoulombCutoff.Infra.Probability.Norms
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Giné--Latała--Zinn moment inequality, decoupled form

Realises [GLZ, Theorem 3.3] as used for `eq:glz` of rev4 (R4.3.2; node A.I6.4), for the
*decoupled* sum `N⁻¹ ∑_{i,j ≤ N} H(z_i, z'_j)` with `(z_i)`, `(z'_j)` independent i.i.d. `μ`:
`‖·‖_q ≤ C (√q ‖H‖₂ + q ‖H‖_op + q^{3/2} N^{-1/2} ‖H‖_row + q² N^{-1} ‖H‖_∞)`, `q ≥ 2`,
with an absolute constant `C`, for symmetric `H` with `∫ H(z, z') dμ(z') = 0` for every `z`.
Differs from the paper: centring is required for every `z` (the paper: almost every); `H` is
symmetric and jointly measurable. The route (reproof by moments or a weaker inequality allowed by
the exponent margins, Q9) is decided in Phase 3; the statement is the paper's.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open scoped ENNReal

universe u

/-- Decoupled GLZ (R4.3.2, A.I6.4): an absolute constant `C` bounds the `L^q` norm of the
decoupled normalised U-statistic by the four-norm expression of `eq:glz`. -/
theorem glz_decoupled_moment :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : Type u) [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
      (N : ℕ) (_ : 1 ≤ N) (q : ℝ) (_ : 2 ≤ q) (H : α → α → ℝ)
      (_ : Measurable (Function.uncurry H)) (_ : ∀ z z', H z z' = H z' z)
      (_ : ∀ z, ∫ z', H z z' ∂μ = 0),
      eLpNorm (fun p : (Fin N → α) × (Fin N → α) => (N : ℝ)⁻¹ * ∑ i, ∑ j, H (p.1 i) (p.2 j))
          (ENNReal.ofReal q)
          ((Measure.pi (fun _ : Fin N => μ)).prod (Measure.pi (fun _ : Fin N => μ))) ≤
        ENNReal.ofReal C *
          (ENNReal.ofReal (Real.sqrt q) * HNorm2 μ H + ENNReal.ofReal q * opNormL2 μ H +
            ENNReal.ofReal (q ^ (3 / 2 : ℝ) / Real.sqrt N) * rowNorm μ H +
            ENNReal.ofReal (q ^ 2 / N) * supNorm H) := by
  sorry

end CoulombCutoff
