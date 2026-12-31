module

public import RieszChaos.ProofsB.S11.M2.M2RowBackground
public import RieszChaos.ProofsB.M6Uniform.M6FiberNoIJUniform
public import RieszChaos.ProofsB.M6Uniform.M6IForceUniform
public import RieszChaos.ProofsB.M6Uniform.M6TailForceUniform

/-!
# m6: uniform-in-`s` `row_background` field

Uniform-in-`s` form of `m2_row_background_proved`: the constant precedes the
single eventual-in-`N` quantifier, `s ∈ [0,T]` is quantified inside it, and
the `row_mean` hypothesis has the same uniform shape.  Uses the uniform
`m6_integral_weighted_noIJ_le`, `m6_integral_iForce_le` and
`m6_integral_forceTail_le`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal

namespace RieszChaos.ProofsB.S11M6

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11
open RieszChaos.ProofsB.S11.M2

/-- The exponent of the bare-force terms: `N^{a_1+κ}/N ≤ h² (b')^{1+d}` in
both rows. -/
lemma m2_forceTerm_le_target (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) ^ (predictionA1 row + predictionKappa) / (N : ℝ) ≤
      (signH row N) ^ 2 * (signBPrime row N) ^ (1 + (row.d : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hexp : predictionA1 row + predictionKappa - 1 ≤
      -2 * (row.h : ℝ) + -(1 + (row.d : ℝ)) * (row.bPrime : ℝ) := by
    have h0 : predictionA1 row + predictionKappa - 1 + 2 * (row.h : ℝ) +
        (1 + (row.d : ℝ)) * (row.bPrime : ℝ) ≤ 0 := by
      unfold predictionA1 predictionKappa
      rcases hrow with rfl | rfl <;>
        norm_num [scalesRowSubcritical, scalesRowCoulomb]
    linarith
  have h1 : (N : ℝ) ^ (predictionA1 row + predictionKappa) / (N : ℝ) =
      (N : ℝ) ^ (predictionA1 row + predictionKappa - 1) := by
    have hsub := Real.rpow_sub hNpos (predictionA1 row + predictionKappa) 1
    rw [Real.rpow_one] at hsub
    exact hsub.symm
  rw [h1]
  have hrhs : (signH row N) ^ 2 * (signBPrime row N) ^ (1 + (row.d : ℝ)) =
      (N : ℝ) ^ (-2 * (row.h : ℝ) + -(1 + (row.d : ℝ)) * (row.bPrime : ℝ)) := by
    have hH : (signH row N) ^ 2 = (N : ℝ) ^ (-2 * (row.h : ℝ)) := by
      unfold signH lengthScale
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
      congr 1
      push_cast
      ring
    have hB : (signBPrime row N) ^ (1 + (row.d : ℝ)) =
        (N : ℝ) ^ (-(1 + (row.d : ℝ)) * (row.bPrime : ℝ)) := by
      unfold signBPrime lengthScale
      rw [← Real.rpow_mul hNpos.le]
      congr 1
      ring
    rw [hH, hB, ← Real.rpow_add hNpos]
  rw [hrhs]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) hexp


end RieszChaos.ProofsB.S11M6
