module

public import RieszChaos.ProofsB.S10.R1.R1Moment02
public import RieszChaos.ProofsB.S10.R1.R1Bound

@[expose] public section
/-!
# S10 `r = 1`: the `L^{4/3}` moment of the `r = 0` mean row

This module discharges the explicit input `R1MomentInput` of `R1Bound`: the
`L^{4/3}` `lintegral` bound of the `r = 0` mean row `rowMeanB1W`, with a
polynomial constant.  It uses `predictionJ_le_poly` (`J^l <= 130 N`), the
pointwise domination `|K - Q_b| <= C |K|`, the `L^{4/3}` row bound of the bare
kernel (`Kforce_rpow43_lintegral_le`) and the elementary inequality
`(sum a_i)^p <= (card)^{p-1} sum a_i^p`.
-/

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace RieszChaos.ProofsB.S10.R1

open RieszChaos RieszChaos.ProofsB
/-- The `r = 1` mean-row bound with the moment input discharged: the only
probabilistic input is the explicit `S9JInput` (and `α ≤ maxSubcriticalAlpha`,
used for the good-event probability and the `L^{4/3}` kernel row bound). -/
theorem B1B0W_mean_proved_of_S9
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {row : ScalesRow}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd2 : (row.d : ℝ) ≤ 2 - α)
    (hαmax : α ≤ maxSubcriticalAlpha)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hS9 : S9JInput α T f χ flow s) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ i j : Fin N,
        (∫ Z, r1RowMean α χ row N flow.Φ s i j Z ∂(productLaw f s N)) ≤
          C * (N : ℝ) ^ η *
            ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) :=
  B1B0W_mean_proved hbase hframe hχ hrow hα hd2 hαmax hs hS9
    (R1MomentInput_proved hbase hframe hχ hrow hα hd2 hαmax hs hS9)

/-- Simultaneous mean bound and integrability of the `r = 1` row mean with
the moment input discharged. -/
theorem B1B0W_mean_proved_and_integrable_of_S9
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {row : ScalesRow}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd2 : (row.d : ℝ) ≤ 2 - α)
    (hαmax : α ≤ maxSubcriticalAlpha)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hS9 : S9JInput α T f χ flow s)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ (hN : 1 ≤ N) (i j : Fin N),
      Integrable (fun Z => r1RowMean α χ row N flow.Φ s i j Z) (productLaw f s N) ∧
        (∫ Z, r1RowMean α χ row N flow.Φ s i j Z ∂(productLaw f s N)) ≤
          C * (N : ℝ) ^ η *
            ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) :=
  B1B0W_mean_proved_and_integrable hbase hframe hχ hrow hα hd2 hαmax hs hS9
    (R1MomentInput_proved hbase hframe hχ hrow hα hd2 hαmax hs hS9) η hη

/-- The exact `S10RowInputs.B1B0W_mean` field with the moment input
discharged (plus the `int_pow` field at `r = 1`). -/
theorem B1B0W_S10RowInputs_fields_of_S9
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {row : ScalesRow}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd2 : (row.d : ℝ) ≤ 2 - α)
    (hαmax : α ≤ maxSubcriticalAlpha)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hS9 : S9JInput α T f χ flow s)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ (hN : 1 ≤ N) (i j : Fin N),
      Integrable (fun Z : Config N =>
        predictionRowMean (predictionIndexSet i j)
          (fun k => predictionBStar (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
            (predictionIndexSet i j)
            (predictionBStar (predictionJMatrix row N (signB row N) flow.Φ s Z)
              (predictionIndexSet i j)
              (fun p => predictionWNoJ α χ row N (signB row N) i j p Z)) k))
        (productLaw f s N) ∧
      (∫ Z : Config N,
        predictionRowMean (predictionIndexSet i j)
          (fun k => predictionBStar (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
            (predictionIndexSet i j)
            (predictionBStar (predictionJMatrix row N (signB row N) flow.Φ s Z)
              (predictionIndexSet i j)
              (fun p => predictionWNoJ α χ row N (signB row N) i j p Z)) k)
        ∂(productLaw f s N)) ≤
        C * (N : ℝ) ^ η *
          ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) :=
  B1B0W_S10RowInputs_fields hbase hframe hχ hrow hα hd2 hαmax hs hS9
    (R1MomentInput_proved hbase hframe hχ hrow hα hd2 hαmax hs hS9) η hη


end RieszChaos.ProofsB.S10.R1
