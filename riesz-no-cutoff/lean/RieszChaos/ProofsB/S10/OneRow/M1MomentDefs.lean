module

public import RieszChaos.ProofsB.S10.AllR.S10AllR
public import RieszChaos.ProofsB.S10.AllR.S10Tail

/-!
# Moment and row-input bundles for the one-row S10 assembly

`S10RowMomentInputs` is the analytic moment bundle used by the conditional
S10 assembly: eventual
`L^p` moments of the `W^{b,-j}` mean row and of the discrepancy mean row, its
mean bound `CΔ N^KΔ`, and the two scalar conditions.  In this directory the
moments are discharged for `p = 4/3`, `KΔ = 0` in `M1MomentBounds.lean`.

`S10RowR0R1RowInputs` packages exactly the three S9-consuming mean bounds
of `S10RowInputs`: `B1W_mean`, `B0W_mean` and `B1B0W_mean`.  It is the
explicit pending-job interface for the one-row S9 adapter.  The production
forms `s10RowInputsR0_eventually` and `B1B0W_S10RowInputs_fields` use the
both-row `S9JInput` (and the latter also assumes
`α ≤ maxSubcriticalAlpha`).  Their three integrability fields are already
proved and are not part of this pending interface.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

namespace RieszChaos.ProofsB.S10.M1

open RieszChaos
open RieszChaos.ProofsB.S10

/-- Explicit analytic moment inputs for the `r ≥ 2` and tail mean rows,
eventual in `N` and uniform over ordered distinct pairs. -/
def S10RowMomentInputs (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ)
    (η : ℝ) : Prop :=
  ∃ p : ℝ, 1 < p ∧ ∃ Cm : ℝ, 0 ≤ Cm ∧ ∃ CΔ : ℝ, ∃ KΔ : ℝ,
    0 ≤ CΔ ∧ KΔ - 100 < η - 1 ∧
    (predictionA1 row + predictionKappa +
      (-predictionA0 row + predictionKappa) * ((n : ℝ) - 1) < -100) ∧
    (∀ᶠ N : ℕ in atTop, ∀ i j : Fin N, i ≠ j →
      MemLp (allRWbMean α χ row N flow s i j)
          (ENNReal.ofReal p) (productLaw f s N) ∧
      (∫ Z, (allRWbMean α χ row N flow s i j Z) ^ p
          ∂(productLaw f s N)) ≤ Cm) ∧
    (∀ᶠ N : ℕ in atTop, ∀ i j : Fin N, i ≠ j →
      Integrable (allRTailDeltaMean (T := T) (f := f) α s N i j)
          (productLaw f s N) ∧
      MemLp (allRTailDeltaMean (T := T) (f := f) α s N i j)
          (ENNReal.ofReal p) (productLaw f s N) ∧
      (∫ Z, (allRTailDeltaMean (T := T) (f := f) α s N i j Z) ^ p
          ∂(productLaw f s N)) ≤ Cm ∧
      (∫ Z, allRTailDeltaMean (T := T) (f := f) α s N i j Z
          ∂(productLaw f s N)) ≤ CΔ * (N : ℝ) ^ KΔ)

/-- The three S9-consuming mean-row fields of `S10RowInputs`
(`B1W_mean`, `B0W_mean`, `B1B0W_mean`), with a single constant and
eventuality in `N` uniform over `i ≠ j`.  This is the pending-job output of
the one-row S9 adapter; the integrability fields `int_B1W`, `int_B0W` and
`int_B1B0W` are already unconditional in production
(`predictionBStar_W_mean_integrable`, `B1B0W_integrable`). -/
structure S10RowR0R1RowInputs (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (s : ℝ)
    (C η : ℝ) : Prop where
  B1W_mean : ∀ᶠ N : ℕ in atTop, ∀ (_hN : 1 ≤ N) (i j : Fin N),
    (∫ Z, predictionRowMean (predictionIndexSet i j)
      (fun k => predictionBStar
        (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
        (predictionIndexSet i j)
        (fun p => predictionWNoJ α χ row N (signB row N) i j p Z) k)
      ∂(productLaw f s N)) ≤
      C * (N : ℝ) ^ η *
        ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹)
  B0W_mean : ∀ᶠ N : ℕ in atTop, ∀ (_hN : 1 ≤ N) (i j : Fin N),
    (∫ Z, predictionRowMean (predictionIndexSet i j)
      (fun k => predictionBStar
        (predictionJMatrix row N (signB row N) flow.Φ s Z)
        (predictionIndexSet i j)
        (fun p => predictionWNoJ α χ row N (signB row N) i j p Z) k)
      ∂(productLaw f s N)) ≤
      C * (N : ℝ) ^ η *
        ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹)
  B1B0W_mean : ∀ᶠ N : ℕ in atTop, ∀ (_hN : 1 ≤ N) (i j : Fin N),
    (∫ Z, predictionRowMean (predictionIndexSet i j)
      (fun k => predictionBStar
        (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
        (predictionIndexSet i j)
        (predictionBStar
          (predictionJMatrix row N (signB row N) flow.Φ s Z)
          (predictionIndexSet i j)
          (fun p => predictionWNoJ α χ row N (signB row N) i j p Z)) k)
      ∂(productLaw f s N)) ≤
      C * (N : ℝ) ^ η *
        ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹)

end RieszChaos.ProofsB.S10.M1
