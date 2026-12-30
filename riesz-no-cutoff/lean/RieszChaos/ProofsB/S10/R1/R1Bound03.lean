module

public import RieszChaos.ProofsB.S10.R1.R1Bound02
public import RieszChaos.ProofsB.S10.R1.R1Diag

@[expose] public section
/-!
# S10: the `r = 1` background row field `B1B0W_mean` (TeX 1660--1669)

This module assembles the exact `r = 1` row bound from the four non-diagonal
region estimates (`lintegral_nA1_le`, `lintegral_nA2_le`, `lintegral_nA3_le`,
`lintegral_nA4_le`), the diagonal comparison with the `r = 0` mean row
(`integral_diagPart_le`), the S9 input `S9JInput` and its leaf bounds
(`exists_nodLeafData`), and the proved `r = 0` bound `predictionBStar_W_mean_le`.

The single remaining analytic input is the `L^p` moment bound
`R1MomentInput` of the `r = 0` mean row (needed only to control the
complement of the good event in the diagonal term); the good-event
probability is discharged from `prediction_good_probability`.  The
integrability field `B1B0W_integrable` is unconditional and proved in
`R1Int.lean`.
-/

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace RieszChaos.ProofsB.S10.R1

open RieszChaos RieszChaos.ProofsB
/-- The deterministic `le_H` field of `S9JInput` from the proved S9
comparison `predictionJ_le_predictionH` (with constant `65`). -/
theorem S9JInput_le_H_proved {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hframe : IsVlasovFrame α T f flow.Φ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (row : ScalesRow), IsSignScaleRow row → ∀ (N : ℕ), 1 ≤ N →
        ∀ lval : ℝ, IsS2Radius row N lval →
        ∀ i k : Fin N, ∀ Z : Config N,
          predictionJ row N lval flow.Φ s i k Z ≤
            K * predictionH row N lval flow.Φ s i k Z := by
  refine ⟨65, by norm_num, ?_⟩
  intro row hrow N hN lval hlval i k Z
  rw [predictionJ_eq_s9]
  have h := predictionJ_le_predictionH flow hframe hrow hN (C := 1) (by norm_num) hlval s hs
    i k Z
  simpa using h

/-- Exact `B1B0W_mean` field of `S10RowInputs` (uniform in `i j`). -/
theorem B1B0W_mean_proved
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {row : ScalesRow}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd2 : (row.d : ℝ) ≤ 2 - α)
    (hαmax : α ≤ maxSubcriticalAlpha)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hS9 : S9JInput α T f χ flow s)
    (hmom : R1MomentInput α T f χ row flow s) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ i j : Fin N,
        (∫ Z, r1RowMean α χ row N flow.Φ s i j Z ∂(productLaw f s N)) ≤
          C * (N : ℝ) ^ η *
            ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) :=
  B1B0W_mean_proved_of_moment hbase hframe hχ hrow hα hd2 hαmax hs hS9 hmom

/-- Simultaneous mean bound and integrability of the `r = 1` row mean,
uniform in `i j`. -/
theorem B1B0W_mean_proved_and_integrable
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {row : ScalesRow}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd2 : (row.d : ℝ) ≤ 2 - α)
    (hαmax : α ≤ maxSubcriticalAlpha)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hS9 : S9JInput α T f χ flow s)
    (hmom : R1MomentInput α T f χ row flow s)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ (hN : 1 ≤ N) (i j : Fin N),
      Integrable (fun Z => r1RowMean α χ row N flow.Φ s i j Z) (productLaw f s N) ∧
        (∫ Z, r1RowMean α χ row N flow.Φ s i j Z ∂(productLaw f s N)) ≤
          C * (N : ℝ) ^ η *
            ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
  obtain ⟨C, hC0, hCev⟩ :=
    B1B0W_mean_proved hbase hframe hχ hrow hα hd2 hαmax hs hS9 hmom η hη
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hCev] with N hN
  intro hN1 i j
  exact ⟨B1B0W_integrable (f := f) (χ := χ) (flow := flow)
    hbase hframe hχ hrow hα hs N hN1 i j, hN i j⟩

/-- The exact `S10RowInputs.B1B0W_mean` field together with the `int_pow`
field at `r = 1`, in the `S10RowInputs` shapes. -/
theorem B1B0W_S10RowInputs_fields
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {row : ScalesRow}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd2 : (row.d : ℝ) ≤ 2 - α)
    (hαmax : α ≤ maxSubcriticalAlpha)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hS9 : S9JInput α T f χ flow s)
    (hmom : R1MomentInput α T f χ row flow s)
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
          ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
  obtain ⟨C, hC0, hCev⟩ :=
    B1B0W_mean_proved_and_integrable hbase hframe hχ hrow hα hd2 hαmax hs hS9 hmom η hη
  exact ⟨C, hC0, hCev⟩


end RieszChaos.ProofsB.S10.R1
