module

public import RieszChaos.ProofsB.S10.R0.S10RowsR0Integrable
public import RieszChaos.ProofsB.S10.R0.S10RowsR0Main

/-!
# Exact `r = 0` `S10RowInputs` fields

`S10RowInputsR0` packages the four `r = 0` fields proved in this directory:
the `B_1^* W^{b,-j}` and `B_0^* W^{b,-j}` mean-row bounds with the exact
`C N^η (h² b^(1+d) + 1/N)` right-hand side, together with their
integrability.  `s10RowInputsR0_eventually` supplies this structure for
every sufficiently large `N` from `S9JInput`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal

namespace RieszChaos.ProofsB.S10

open RieszChaos

/-- The exact `r = 0` fields of `S10RowInputs`: `B1W_mean`, `B0W_mean` and
their integrability. -/
structure S10RowInputsR0 (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (s : ℝ) (N : ℕ)
    (i j : Fin N) (C η : ℝ) : Prop where
  B1W_mean :
    (∫ Z, predictionRowMean (predictionIndexSet i j)
      (fun k => predictionBStar
        (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
        (predictionIndexSet i j)
        (fun p => predictionWNoJ α χ row N (signB row N) i j p Z) k)
      ∂(productLaw f s N)) ≤
      C * (N : ℝ) ^ η *
        ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹)
  B0W_mean :
    (∫ Z, predictionRowMean (predictionIndexSet i j)
      (fun k => predictionBStar
        (predictionJMatrix row N (signB row N) flow.Φ s Z)
        (predictionIndexSet i j)
        (fun p => predictionWNoJ α χ row N (signB row N) i j p Z) k)
      ∂(productLaw f s N)) ≤
      C * (N : ℝ) ^ η *
        ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹)
  int_B1W :
    Integrable (fun Z => predictionRowMean (predictionIndexSet i j)
      (fun k => predictionBStar
        (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
        (predictionIndexSet i j)
        (fun p => predictionWNoJ α χ row N (signB row N) i j p Z) k))
      (productLaw f s N)
  int_B0W :
    Integrable (fun Z => predictionRowMean (predictionIndexSet i j)
      (fun k => predictionBStar
        (predictionJMatrix row N (signB row N) flow.Φ s Z)
        (predictionIndexSet i j)
        (fun p => predictionWNoJ α χ row N (signB row N) i j p Z) k))
      (productLaw f s N)

set_option maxHeartbeats 700000 in
/-- Exact `r = 0` `S10RowInputs` fields hold eventually in `N` with a single
constant `C ≥ 0`, uniformly over `i, j`, from the explicit `S9JInput`. -/
theorem s10RowInputsR0_eventually
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {s : ℝ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hα : IsRieszExponent α)
    (hd2 : (row.d : ℝ) ≤ 2 - α) (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hS9 : S9JInput α T f χ flow s)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ (hN : 1 ≤ N) (i j : Fin N),
      S10RowInputsR0 α T f χ row flow s N i j C η := by
  obtain ⟨C, hC0, hCev⟩ :=
    predictionBStar_W_mean_le hbase hframe hχ hrow hα hd2 hs hS9 η hη
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hCev] with N hNev
  intro hN i j
  have hB1 := hNev hN i j (signBPrime row N) (Or.inr rfl)
  have hB0 := hNev hN i j (signB row N) (Or.inl rfl)
  exact
    { B1W_mean := hB1.2
      B0W_mean := hB0.2
      int_B1W := predictionBStar_W_mean_integrable hbase hframe hχ hrow hα hs
        hN i j (Or.inr rfl)
      int_B0W := predictionBStar_W_mean_integrable hbase hframe hχ hrow hα hs
        hN i j (Or.inl rfl) }

end RieszChaos.ProofsB.S10
