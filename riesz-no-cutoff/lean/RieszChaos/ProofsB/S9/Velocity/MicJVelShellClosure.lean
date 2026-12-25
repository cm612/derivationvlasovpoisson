module

public import RieszChaos.ProofsB.S9.Velocity.MicJVelShellBound
public import RieszChaos.ProofsB.S9.MicJWeighted

/-!
# S9 velocity shell: unconditional weighted expectation of `eq:J`

Combines the proved spatial and velocity shell bounds with
`predictionJWeightedExpectation_le` of `MicJWeighted.lean`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace BigOperators ENNReal

namespace RieszChaos

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-- The weighted second estimate of `eq:J` (TeX 1589–1610), unconditional
for `1 < α ≤ maxSubcriticalAlpha`. -/
theorem predictionJWeightedExpectation_proved_of_maxSubcriticalAlpha
    (hbase : BaseProfile α T f) (flow : IndependentVlasovFlow α T f)
    (hframe : IsVlasovFrame α T f flow.Φ)
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    {row : ScalesRow} (hrow : IsSignScaleRow row)
    {C : ℝ} (hC : 0 ≤ C) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (z : Phase) (ζ : Pos) :
    ∀ η : ℝ, 0 < η → ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ N : ℕ in atTop,
      ∀ lval : ℝ, IsS2Radius row N lval →
        predictionJWeightedExpectation f α C row N lval flow.Φ s z ζ ≤
          K * (N : ℝ) ^ η / (N : ℝ) := by
  have hα : IsRieszExponent α := by
    refine ⟨hα1, ?_⟩
    rw [maxSubcriticalAlpha_eq] at hαmax
    norm_num at hαmax ⊢
    linarith
  have hS : MicJSpatialShellBound α T f flow :=
    micJSpatialShellBound_proved_of_maxSubcriticalAlpha hbase flow hframe hα1 hαmax
  have hV : MicJVelocityShellBound α T f flow :=
    micJVelocityShellBound_proved_of_maxSubcriticalAlpha hbase flow hframe hα1 hαmax
  exact predictionJWeightedExpectation_le hbase flow hframe hα hS hV hrow hC hs z ζ

end RieszChaos
