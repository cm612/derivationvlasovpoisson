module

public import CoulombCutoff.Infra.Probability.GLZ

/-!
# `eq:glz` for the undecoupled U-statistic

Realises `eq:glz` of rev4 (R4.3.2; node A.I6.5), derived from the decoupled inequality (A.I6.4) by
random 2-colouring and Jensen (rev4 L403--407): for i.i.d. `z₁,…,z_N ~ μ`, symmetric `H` centred in
each variable and `q ≥ 2`,
`‖N⁻¹ ∑_{i<j} H(z_i, z_j)‖_q ≤ C (√q ‖H‖₂ + q ‖H‖_op + q^{3/2} N^{-1/2} ‖H‖_row + q² N^{-1} ‖H‖_∞)`.
Differs from the paper: absolute constant explicit as an existential; centring for every `z`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open scoped ENNReal

universe u

/-- `eq:glz` (R4.3.2, A.I6.5): moment bound for `N⁻¹ ∑_{i<j} H(z_i, z_j)` under `μ^{⊗N}`. -/
theorem glz_undecoupled_moment :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : Type u) [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
      (N : ℕ) (_ : 1 ≤ N) (q : ℝ) (_ : 2 ≤ q) (H : α → α → ℝ)
      (_ : Measurable (Function.uncurry H)) (_ : ∀ z z', H z z' = H z' z)
      (_ : ∀ z, ∫ z', H z z' ∂μ = 0),
      eLpNorm (fun Z : Fin N → α => (N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i, H (Z i) (Z j))
          (ENNReal.ofReal q) (Measure.pi (fun _ : Fin N => μ)) ≤
        ENNReal.ofReal C *
          (ENNReal.ofReal (Real.sqrt q) * HNorm2 μ H + ENNReal.ofReal q * opNormL2 μ H +
            ENNReal.ofReal (q ^ (3 / 2 : ℝ) / Real.sqrt N) * rowNorm μ H +
            ENNReal.ofReal (q ^ 2 / N) * supNorm H) := by
  sorry

end CoulombCutoff
