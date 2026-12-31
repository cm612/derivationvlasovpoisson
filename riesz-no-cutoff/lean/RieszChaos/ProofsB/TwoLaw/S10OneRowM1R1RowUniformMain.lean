module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S10.OneRow.M1R1RowUniformMain
public import RieszChaos.ProofsB.TwoLaw.S10OneRowM1R1RowUniformAssemble
public import RieszChaos.ProofsB.TwoLaw.S10OneRowM1R1RowUniformMomentDefs
public import RieszChaos.ProofsB.TwoLaw.S10RowControlUniform
public import RieszChaos.ProofsB.TwoLaw.S9RowUniformAdapter

/-! Version for two laws of
`RieszChaos.ProofsB.S10.OneRow.M1R1RowUniformMain`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S10.R1

open RieszChaos RieszChaos.ProofsB RieszChaos.ProofsB.S10.RowS9

theorem B1B0W_mean_proved_row_uniform_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {row : ScalesRow}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd2 : (row.d : ℝ) ≤ 2 - α) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (hN : 1 ≤ N) (i j : Fin N),
        (∫ Z, r1RowMean α χ row N flow.Φ s i j Z ∂(productLaw (lawN N) s N)) ≤
          C * (N : ℝ) ^ η *
            ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
  intro η hη
  have hS9 : S9JInputRowUniform_gen lawD α T f χ row flow :=
    s9JInputRowUniform_proved_gen hbase hframe hχ hrow hα hd2
  have hmom : RieszChaos.ProofsB.S10.M1.R1MomentInputUniform_gen lawN α T f χ row flow :=
    RieszChaos.ProofsB.S10.M1.R1MomentInput_uniform_of_hd2_gen hbase hframe hχ hrow hα hd2
  obtain ⟨C, hC0, hCev⟩ := B1B0W_mean_proved_of_moment_row_uniform_gen
    hbase hframe hχ hrow hα hd2 hS9 hmom η hη
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hCev] with N hN
  intro s hs hN1 i j
  exact hN s hs i j

end RieszChaos.ProofsB.S10.R1

namespace RieszChaos.ProofsB.S10.M1

open RieszChaos RieszChaos.ProofsB RieszChaos.ProofsB.S10 RieszChaos.ProofsB.S10.R1

theorem s10RowR0R1RowInputs_uniform_proved_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {row : ScalesRow}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hα : IsRieszExponent α)
    (hd2 : (row.d : ℝ) ≤ 2 - α) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∀ (hN : 1 ≤ N) (i j : Fin N),
        (∫ Z, predictionRowMean (predictionIndexSet i j)
          (fun k => predictionBStar
            (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
            (predictionIndexSet i j)
            (fun p => predictionWNoJ α χ row N (signB row N) i j p Z) k)
          ∂(productLaw (lawN N) s N)) ≤
          C * (N : ℝ) ^ η *
            ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) ∧
        (∫ Z, predictionRowMean (predictionIndexSet i j)
          (fun k => predictionBStar
            (predictionJMatrix row N (signB row N) flow.Φ s Z)
            (predictionIndexSet i j)
            (fun p => predictionWNoJ α χ row N (signB row N) i j p Z) k)
          ∂(productLaw (lawN N) s N)) ≤
          C * (N : ℝ) ^ η *
            ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) ∧
        (∫ Z, predictionRowMean (predictionIndexSet i j)
          (fun k => predictionBStar
            (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
            (predictionIndexSet i j)
            (predictionBStar
              (predictionJMatrix row N (signB row N) flow.Φ s Z)
              (predictionIndexSet i j)
              (fun p => predictionWNoJ α χ row N (signB row N) i j p Z)) k)
          ∂(productLaw (lawN N) s N)) ≤
          C * (N : ℝ) ^ η *
            ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
  obtain ⟨C0, hC00, hC0ev⟩ :=
    RieszChaos.ProofsB.S10.RowS9.s10RowInputsR0_eventually_row_uniform_proved_gen
      hbase hframe hχ hrow hα hd2 η hη
  obtain ⟨C1, hC10, hC1ev⟩ :=
    RieszChaos.ProofsB.S10.R1.B1B0W_mean_proved_row_uniform_gen
      (f := f) (χ := χ) (flow := flow) (row := row)
      hbase hframe hχ hrow hα hd2 η hη
  refine ⟨max C0 C1, le_max_of_le_left hC00, ?_⟩
  filter_upwards [hC0ev, hC1ev] with N hC0N hC1N
  intro s hs hN i j
  have hR0 := hC0N s hs hN i j
  have hB := hC1N s hs hN i j
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hNη0 : 0 ≤ (N : ℝ) ^ η := Real.rpow_nonneg hNpos.le η
  have hB := hB
  have hBnn : 0 ≤ (signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) +
      (N : ℝ)⁻¹ := by
    have h1 : 0 ≤ (signH row N) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (signB row N) ^ (1 + (row.d : ℝ)) :=
      Real.rpow_nonneg (signB_pos' row hN).le _
    positivity
  have hnn : 0 ≤ C0 := hC00
  have hnn1 : 0 ≤ C1 := hC10
  refine ⟨?_, ?_, ?_⟩
  · calc (∫ Z, predictionRowMean (predictionIndexSet i j)
        (fun k => predictionBStar
          (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
          (predictionIndexSet i j)
          (fun p => predictionWNoJ α χ row N (signB row N) i j p Z) k)
        ∂(productLaw (lawN N) s N))
        ≤ C0 * (N : ℝ) ^ η *
            ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) :=
          hR0.B1W_mean
      _ ≤ max C0 C1 * (N : ℝ) ^ η *
            ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hNη0) hBnn
          exact le_max_left _ _
  · calc (∫ Z, predictionRowMean (predictionIndexSet i j)
        (fun k => predictionBStar
          (predictionJMatrix row N (signB row N) flow.Φ s Z)
          (predictionIndexSet i j)
          (fun p => predictionWNoJ α χ row N (signB row N) i j p Z) k)
        ∂(productLaw (lawN N) s N))
        ≤ C0 * (N : ℝ) ^ η *
            ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) :=
          hR0.B0W_mean
      _ ≤ max C0 C1 * (N : ℝ) ^ η *
            ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hNη0) hBnn
          exact le_max_left _ _
  · calc (∫ Z, predictionRowMean (predictionIndexSet i j)
        (fun k => predictionBStar
          (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
          (predictionIndexSet i j)
          (predictionBStar
            (predictionJMatrix row N (signB row N) flow.Φ s Z)
            (predictionIndexSet i j)
            (fun p => predictionWNoJ α χ row N (signB row N) i j p Z)) k)
        ∂(productLaw (lawN N) s N))
        = (∫ Z, r1RowMean α χ row N flow.Φ s i j Z ∂(productLaw (lawN N) s N)) := rfl
      _ ≤ C1 * (N : ℝ) ^ η *
            ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := hB
      _ ≤ max C0 C1 * (N : ℝ) ^ η *
            ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hNη0) hBnn
          exact le_max_right _ _

end RieszChaos.ProofsB.S10.M1
