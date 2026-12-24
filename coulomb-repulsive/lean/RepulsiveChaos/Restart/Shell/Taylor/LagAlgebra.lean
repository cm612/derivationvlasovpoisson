module

public import RepulsiveChaos.Restart.Defs

/-! TS1: pure inner-product algebra for the second-order remainder of a pair term at one lag.
With `Σ = Sg`, `Σ' = Sg'`, `k = K X`, `k' = K X'`, `A = DK(X)`, `h = X' - X`, `h₁` the linear part of `h`,
`ℓ = a - b` the linear part of `Σ' - Σ`, the difference is the four-term sum below. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology

/-- (TS1) Second-order remainder of the pair term at one lag, as a pure inner-product estimate. -/
theorem pair_taylor_algebra (Sg Sg' a b k k' : Pos) (A : Pos →L[ℝ] Pos) (h h₁ : Pos) :
    |inner ℝ Sg' k' - inner ℝ Sg k - (inner ℝ (a-b) k + inner ℝ Sg (A h₁))| ≤
      ‖Sg'‖*‖k'-k-A h‖ + ‖Sg'‖*(‖A‖*‖h-h₁‖) + ‖Sg'-Sg‖*(‖A‖*‖h₁‖) + ‖Sg'-Sg-(a-b)‖*‖k‖ := by
  have key : inner ℝ Sg' k' - inner ℝ Sg k - (inner ℝ (a-b) k + inner ℝ Sg (A h₁)) =
      inner ℝ Sg' (k'-k-A h) + inner ℝ Sg' (A (h-h₁)) + inner ℝ (Sg'-Sg) (A h₁) +
        inner ℝ (Sg'-Sg-(a-b)) k := by
    simp only [map_sub, inner_sub_left, inner_sub_right]
    ring
  rw [key]
  have e1 := abs_real_inner_le_norm Sg' (k'-k-A h)
  have e2 := abs_real_inner_le_norm Sg' (A (h-h₁))
  have e3 := abs_real_inner_le_norm (Sg'-Sg) (A h₁)
  have e4 := abs_real_inner_le_norm (Sg'-Sg-(a-b)) k
  have f2 : ‖A (h-h₁)‖ ≤ ‖A‖*‖h-h₁‖ := A.le_opNorm _
  have f3 : ‖A h₁‖ ≤ ‖A‖*‖h₁‖ := A.le_opNorm _
  have g2 : ‖Sg'‖*‖A (h-h₁)‖ ≤ ‖Sg'‖*(‖A‖*‖h-h₁‖) :=
    mul_le_mul_of_nonneg_left f2 (norm_nonneg _)
  have g3 : ‖Sg'-Sg‖*‖A h₁‖ ≤ ‖Sg'-Sg‖*(‖A‖*‖h₁‖) :=
    mul_le_mul_of_nonneg_left f3 (norm_nonneg _)
  have h12 := abs_add_le (inner ℝ Sg' (k'-k-A h) + inner ℝ Sg' (A (h-h₁)) + inner ℝ (Sg'-Sg) (A h₁))
    (inner ℝ (Sg'-Sg-(a-b)) k)
  have h123 := abs_add_le (inner ℝ Sg' (k'-k-A h) + inner ℝ Sg' (A (h-h₁))) (inner ℝ (Sg'-Sg) (A h₁))
  have h1 := abs_add_le (inner ℝ Sg' (k'-k-A h)) (inner ℝ Sg' (A (h-h₁)))
  linarith

end RepulsiveChaos
