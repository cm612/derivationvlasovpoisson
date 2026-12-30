module

public import RieszChaos.ProofsB.S5.Sharp.SharpInitialVariation
public import RieszChaos.ProofsB.S5.Variation.S5InitialVariationResults

/-!
# Sharpened initial bounds for the actual background and tested paths

Consequences of `SharpInitialVariation` for the actual `t = 0` background and
tested paths of `S5VariationInput`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos.ProofsB.S10

open RieszChaos

/-- Sharpened form of `initialVariationBounds_le`: the additive velocity
coefficient carries the offset factor `u ≤ signH row N`. -/
theorem initialVariationBounds_le_sharp
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {Φ : ℝ → ℝ → Phase → Phase} {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    (hrow : IsSignScaleRow row) (hN : 2 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T) (Z : Config N) :
    ∃ C1 C2 : ℝ, 0 ≤ C1 ∧ 0 ≤ C2 ∧
      (∀ k ∈ predictionIndexSet i j, ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
        variationSize (backgroundVariation α χ row Φ n s N i j 0 k u Z) u ≤
          C1 * ‖predictionDelta α f s N Z k‖ +
            C2 * (1 + u * ‖velocity (Z k)‖)) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
        variationSize (testedVariation α χ row Φ n s N i j i 0 u Z) u ≤
          C1 * ‖predictionDelta α f s N Z i‖ +
            C2 * (1 + u * ‖velocity (Z i)‖)) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
        variationSize (testedVariation α χ row Φ n s N i j j 0 u Z) u ≤
          C1 * ‖predictionDelta α f s N Z j‖ +
            C2 * (1 + u * ‖velocity (Z j)‖)) := by
  have hN1 : 1 ≤ N := by omega
  have hHnonneg : 0 ≤ signH row N := (signH_pos'' row hN1).le
  have hHlt : signH row N < 1 := signH_lt_one_of_two_le row hrow hN
  obtain ⟨C1, C2, hC1, hC2, hC⟩ := variationSize_independentVariation_le_sharp
    (α := α) (T := T) (f := f) (Φ := Φ) hα hf hΦ hs hT
  refine ⟨C1, C2, hC1, hC2, ?_, ?_, ?_⟩
  · intro k _ u hu
    rw [backgroundVariation_zero_eq]
    exact hC N Z k u hu.1 (lt_of_le_of_lt hu.2 hHlt)
  · intro u hu
    rw [testedVariation_zero_eq]
    exact hC N Z i u hu.1 (lt_of_le_of_lt hu.2 hHlt)
  · intro u hu
    rw [testedVariation_zero_eq]
    exact hC N Z j u hu.1 (lt_of_le_of_lt hu.2 hHlt)

/-- The `signH` form of the sharpened initial bound:
`C1 |Δ_k| + C2 (1 + signH row N * |v_k|)`. -/
theorem initialVariationBounds_le_sharp_signH
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {Φ : ℝ → ℝ → Phase → Phase} {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    (hrow : IsSignScaleRow row) (hN : 2 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T) (Z : Config N) :
    ∃ C1 C2 : ℝ, 0 ≤ C1 ∧ 0 ≤ C2 ∧
      (∀ k ∈ predictionIndexSet i j,
        ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
        variationSize (backgroundVariation α χ row Φ n s N i j 0 k u Z) u ≤
          C1 * ‖predictionDelta α f s N Z k‖ +
            C2 * (1 + signH row N * ‖velocity (Z k)‖)) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
        variationSize (testedVariation α χ row Φ n s N i j i 0 u Z) u ≤
          C1 * ‖predictionDelta α f s N Z i‖ +
            C2 * (1 + signH row N * ‖velocity (Z i)‖)) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
        variationSize (testedVariation α χ row Φ n s N i j j 0 u Z) u ≤
          C1 * ‖predictionDelta α f s N Z j‖ +
            C2 * (1 + signH row N * ‖velocity (Z j)‖)) := by
  obtain ⟨C1, C2, hC1, hC2, hsharp⟩ :=
    initialVariationBounds_le_sharp hα hf hΦ hrow hN hs hT Z
  refine ⟨C1, C2, hC1, hC2, ?_, ?_, ?_⟩
  · intro k hk u hu
    have h := hsharp.1 k hk u hu
    have hle : u * ‖velocity (Z k)‖ ≤ signH row N * ‖velocity (Z k)‖ :=
      mul_le_mul_of_nonneg_right hu.2 (norm_nonneg _)
    have hnn : 0 ≤ C2 := hC2
    exact h.trans (by gcongr)
  · intro u hu
    have h := hsharp.2.1 u hu
    have hle : u * ‖velocity (Z i)‖ ≤ signH row N * ‖velocity (Z i)‖ :=
      mul_le_mul_of_nonneg_right hu.2 (norm_nonneg _)
    exact h.trans (by gcongr)
  · intro u hu
    have h := hsharp.2.2 u hu
    have hle : u * ‖velocity (Z j)‖ ≤ signH row N * ‖velocity (Z j)‖ :=
      mul_le_mul_of_nonneg_right hu.2 (norm_nonneg _)
    exact h.trans (by gcongr)


end RieszChaos.ProofsB.S10
