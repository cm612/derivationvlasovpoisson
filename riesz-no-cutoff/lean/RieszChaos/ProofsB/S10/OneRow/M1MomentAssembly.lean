module

public import RieszChaos.ProofsB.S10.OneRow.M1AllRWbMoment
public import RieszChaos.ProofsB.S10.OneRow.M1DeltaL1
public import RieszChaos.ProofsB.S10.OneRow.M1MomentDefs

/-!
# Instantiating `S10RowMomentInputs` at `p = 4 / 3`, `KΔ = 0`

Combines `allRWbMean_moment_rpow43` and `allRTailDeltaMean_fields` into
`S10RowMomentInputs`.  The only remaining scalar input is `hTailExp`
(`predictionA1 + κ + (-predictionA0 + κ)(n - 1) < -100`), which holds for
all `n ≥ n₀` for an explicit threshold `n₀` depending only on the sign row;
`exists_nat_tailExp` records this.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal Topology

namespace RieszChaos.ProofsB.S10.M1

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10

/-- The tail exponent condition holds for all sufficiently large `n`. -/
lemma exists_nat_tailExp (row : ScalesRow) (hrow : IsSignScaleRow row) :
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      predictionA1 row + predictionKappa +
        (-predictionA0 row + predictionKappa) * ((n : ℝ) - 1) < -100 := by
  have hA0 : predictionKappa < predictionA0 row := predictionKappa_lt_A0 row hrow
  have hA1 : predictionA1 row + 2 * predictionKappa < predictionA0 row :=
    predictionA1_add_two_kappa_lt_A0 row hrow
  have hpos : 0 < predictionA0 row - predictionKappa := by linarith
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt
    (100 / (predictionA0 row - predictionKappa) + 2)
  refine ⟨max 3 n₀, le_max_left _ _, ?_⟩
  intro n hn
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have hnn : n₀ ≤ n := le_trans (le_max_right _ _) hn
  have hgt : 100 / (predictionA0 row - predictionKappa) + 2 < (n : ℝ) :=
    lt_of_lt_of_le hn₀ (Nat.cast_le.mpr hnn)
  have h1 : 100 < (predictionA0 row - predictionKappa) * ((n : ℝ) - 2) := by
    have hmul := mul_lt_mul_of_pos_right hgt hpos
    have hsimp : (100 / (predictionA0 row - predictionKappa) + 2) *
        (predictionA0 row - predictionKappa) =
        100 + 2 * (predictionA0 row - predictionKappa) := by field_simp
    have hmul' : 100 + 2 * (predictionA0 row - predictionKappa) <
        (n : ℝ) * (predictionA0 row - predictionKappa) := by
      calc 100 + 2 * (predictionA0 row - predictionKappa)
          = (100 / (predictionA0 row - predictionKappa) + 2) *
              (predictionA0 row - predictionKappa) := hsimp.symm
        _ < (n : ℝ) * (predictionA0 row - predictionKappa) := hmul
    nlinarith [hmul']
  have h2 : predictionA1 row + predictionKappa <
      predictionA0 row - predictionKappa := by linarith
  have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hrel : (predictionA0 row - predictionKappa) * ((n : ℝ) - 1) =
      (predictionA0 row - predictionKappa) * ((n : ℝ) - 2) +
        (predictionA0 row - predictionKappa) := by ring
  have hExpr : predictionA1 row + predictionKappa +
        (-predictionA0 row + predictionKappa) * ((n : ℝ) - 1) =
      (predictionA1 row + predictionKappa) -
        (predictionA0 row - predictionKappa) * ((n : ℝ) - 1) := by ring
  rw [hExpr, hrel]
  nlinarith

/-- The moment bundle `S10RowMomentInputs` holds with `p = 4 / 3` and
`KΔ = 0` from the profile/frame/cutoff hypotheses and the scalar tail
exponent condition. -/
theorem s10RowMomentInputs_of_moments
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {η : ℝ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hα2 : α ≤ 2)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hη : 0 < η)
    (hTailExp : predictionA1 row + predictionKappa +
      (-predictionA0 row + predictionKappa) * ((n : ℝ) - 1) < -100) :
    S10RowMomentInputs α T f χ row flow n s η := by
  classical
  obtain ⟨Cw, hCw0, hWb⟩ :=
    allRWbMean_moment_rpow43 (T := T) (f := f) (flow := flow)
      hbase hframe hχ hrow hα hα2 hs
  obtain ⟨Cmd, CΔ, hCmd0, hCΔ0, hΔ⟩ :=
    allRTailDeltaMean_fields (T := T) (f := f) (flow := flow)
      hbase hframe hα hα2 hs
  let Cm : ℝ := max Cw Cmd
  have hCm0 : 0 ≤ Cm := le_max_of_le_left hCw0
  have hWb_le : Cw ≤ Cm := le_max_left _ _
  have hΔ_le : Cmd ≤ Cm := le_max_right _ _
  have hWb_ev : ∀ᶠ N : ℕ in atTop, ∀ i j : Fin N, i ≠ j →
      MemLp (allRWbMean α χ row N flow s i j)
          (ENNReal.ofReal (4 / 3 : ℝ)) (productLaw f s N) ∧
      (∫ Z, (allRWbMean α χ row N flow s i j Z) ^ (4 / 3 : ℝ)
          ∂(productLaw f s N)) ≤ Cm := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN i j _hij
    obtain ⟨hmem, hmom⟩ := hWb N hN i j
    exact ⟨hmem, le_trans hmom hWb_le⟩
  have hΔ_ev : ∀ᶠ N : ℕ in atTop, ∀ i j : Fin N, i ≠ j →
      Integrable (allRTailDeltaMean (T := T) (f := f) α s N i j)
          (productLaw f s N) ∧
      MemLp (allRTailDeltaMean (T := T) (f := f) α s N i j)
          (ENNReal.ofReal (4 / 3 : ℝ)) (productLaw f s N) ∧
      (∫ Z, (allRTailDeltaMean (T := T) (f := f) α s N i j Z) ^ (4 / 3 : ℝ)
          ∂(productLaw f s N)) ≤ Cm ∧
      (∫ Z, allRTailDeltaMean (T := T) (f := f) α s N i j Z
          ∂(productLaw f s N)) ≤ CΔ * (N : ℝ) ^ (0 : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN i j _hij
    obtain ⟨hint, hmem, hmom, hmean⟩ := hΔ N hN i j
    exact ⟨hint, hmem, le_trans hmom hΔ_le, by simpa using hmean⟩
  exact ⟨4 / 3, by norm_num, Cm, hCm0, CΔ, 0, hCΔ0, by linarith, hTailExp,
    hWb_ev, hΔ_ev⟩

end RieszChaos.ProofsB.S10.M1
