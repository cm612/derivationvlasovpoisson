module

public import RieszChaos.ProofsB.S5.Sharp.SharpTimeDefect
public import RieszChaos.ProofsB.S5.Variation.S5InitialVariationResults

/-!
# Time-sharpened initial variation for `s > 0`

For `s > 0` the ambient derivative at `u = 0` is genuine, so the additive
constant disappears completely: the initial variation is bounded by
`C1 |Delta_k| + C2 u (1 + |v_k|)` for all `u in [0, 1)`.  In particular, on
`[0, signH row N]` the remainder is `C2 signH row N (1 + |v_k|)`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos.ProofsB.S10

open RieszChaos

/-- For `s > 0`, the initial independent variation satisfies
`|𝒯V| + |𝒯X|/u ≤ C1 |Δ_k| + C2 u (1 + |v_k|)` uniformly in `u ∈ [0,1)`. -/
theorem variationSize_independentVariation_le_sharp_time
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T) (hs0 : 0 < s) :
    ∃ C1 C2 : ℝ, 0 ≤ C1 ∧ 0 ≤ C2 ∧
      ∀ (N : ℕ) (Z : Config N) (k : Fin N) (u : ℝ),
        0 ≤ u → u < 1 →
        variationSize (independentVariation α Φ N s u Z k) u ≤
          C1 * ‖predictionDelta α f s N Z k‖ +
            C2 * u * (1 + ‖velocity (Z k)‖) := by
  obtain ⟨C, hC0, hCspec⟩ := norm_fderiv_independentPath_sub_id_le
    (α := α) (T := T) (f := f) (Φ := Φ) hf.toBaseProfile hΦ hs hT
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 1)
  obtain ⟨C2, hC2, hdef⟩ :=
    variationSize_defect_le_sharp_time (α := α) (T := T) (f := f) (Φ := Φ)
      hα hf hΦ hs hT
  refine ⟨1 + 2 * C, C2, by linarith, hC2, ?_⟩
  intro N Z k u hu0 hult1
  by_cases huz : u = 0
  · subst huz
    rw [independentVariation_zero_of_pos α f hΦ hs hT hs0 Z k]
    simp [variationSize, velocity, position]
    change ‖predictionDelta α f s N Z k‖ ≤
      (1 + 2 * C) * ‖predictionDelta α f s N Z k‖
    calc ‖predictionDelta α f s N Z k‖
        = 1 * ‖predictionDelta α f s N Z k‖ := (one_mul _).symm
      _ ≤ (1 + 2 * C) * ‖predictionDelta α f s N Z k‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · have hupos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm huz)
    rw [independentVariation_eq_defect_add_delta α f hΦ hs hT hupos hult1 Z k]
    have hLu : ‖fderiv ℝ (fun z : Phase => Φ (s + u) s z) (Z k) -
        ContinuousLinearMap.id ℝ Phase‖ ≤ C * u := by
      have hb := hCspec u ⟨hu0, by linarith⟩ (Z k)
      simpa [independentPath] using hb
    have hbound_def := hdef N Z k u hu0 (le_of_lt hult1)
    have hbound_delta := variationSize_fderiv_zero_delta_le α Φ s u Z k
      (predictionDelta α f s N Z k) hC0 hu0 (by linarith) hLu
    have hadd := variationSize_add_le
      (independentTimeTranslationDefect α f Φ N s u Z k)
      (fderiv ℝ (fun z : Phase => Φ (s + u) s z) (Z k)
        (0, predictionDelta α f s N Z k)) hu0
    calc variationSize
          (independentTimeTranslationDefect α f Φ N s u Z k +
            fderiv ℝ (fun z : Phase => Φ (s + u) s z) (Z k)
              (0, predictionDelta α f s N Z k)) u
        ≤ variationSize (independentTimeTranslationDefect α f Φ N s u Z k) u +
            variationSize (fderiv ℝ (fun z : Phase => Φ (s + u) s z) (Z k)
              (0, predictionDelta α f s N Z k)) u := hadd
      _ ≤ C2 * u * (1 + ‖velocity (Z k)‖) +
            (1 + 2 * C) * ‖predictionDelta α f s N Z k‖ :=
          add_le_add hbound_def hbound_delta
      _ = (1 + 2 * C) * ‖predictionDelta α f s N Z k‖ +
            C2 * u * (1 + ‖velocity (Z k)‖) := by ring

/-- Time-sharpened `t = 0` bounds for the actual background and tested paths
at `s > 0`: the remainder is `C2 u (1 + |v|)`. -/
theorem initialVariationBounds_le_sharp_time
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {Φ : ℝ → ℝ → Phase → Phase} {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    (hrow : IsSignScaleRow row) (hN : 2 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T) (hs0 : 0 < s) (Z : Config N) :
    ∃ C1 C2 : ℝ, 0 ≤ C1 ∧ 0 ≤ C2 ∧
      (∀ k ∈ predictionIndexSet i j, ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
        variationSize (backgroundVariation α χ row Φ n s N i j 0 k u Z) u ≤
          C1 * ‖predictionDelta α f s N Z k‖ +
            C2 * u * (1 + ‖velocity (Z k)‖)) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
        variationSize (testedVariation α χ row Φ n s N i j i 0 u Z) u ≤
          C1 * ‖predictionDelta α f s N Z i‖ +
            C2 * u * (1 + ‖velocity (Z i)‖)) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
        variationSize (testedVariation α χ row Φ n s N i j j 0 u Z) u ≤
          C1 * ‖predictionDelta α f s N Z j‖ +
            C2 * u * (1 + ‖velocity (Z j)‖)) := by
  have hN1 : 1 ≤ N := by omega
  have hHlt : signH row N < 1 := signH_lt_one_of_two_le row hrow hN
  obtain ⟨C1, C2, hC1, hC2, hC⟩ :=
    variationSize_independentVariation_le_sharp_time hα hf hΦ hs hT hs0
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

/-- The `signH` form at `s > 0`: `C1 |Δ_k| + C2 signH row N (1 + |v_k|)`. -/
theorem initialVariationBounds_le_sharp_time_signH
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {Φ : ℝ → ℝ → Phase → Phase} {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    (hrow : IsSignScaleRow row) (hN : 2 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T) (hs0 : 0 < s) (Z : Config N) :
    ∃ C1 C2 : ℝ, 0 ≤ C1 ∧ 0 ≤ C2 ∧
      (∀ k ∈ predictionIndexSet i j,
        ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
        variationSize (backgroundVariation α χ row Φ n s N i j 0 k u Z) u ≤
          C1 * ‖predictionDelta α f s N Z k‖ +
            C2 * signH row N * (1 + ‖velocity (Z k)‖)) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
        variationSize (testedVariation α χ row Φ n s N i j i 0 u Z) u ≤
          C1 * ‖predictionDelta α f s N Z i‖ +
            C2 * signH row N * (1 + ‖velocity (Z i)‖)) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
        variationSize (testedVariation α χ row Φ n s N i j j 0 u Z) u ≤
          C1 * ‖predictionDelta α f s N Z j‖ +
            C2 * signH row N * (1 + ‖velocity (Z j)‖)) := by
  have hN1 : 1 ≤ N := by omega
  have hHnonneg : 0 ≤ signH row N := (signH_pos'' row hN1).le
  obtain ⟨C1, C2, hC1, hC2, hsharp⟩ :=
    initialVariationBounds_le_sharp_time hα hf hΦ hrow hN hs hT hs0 Z
  refine ⟨C1, C2, hC1, hC2, ?_, ?_, ?_⟩
  · intro k hk u hu
    have h := hsharp.1 k hk u hu
    have hle : u * (1 + ‖velocity (Z k)‖) ≤
        signH row N * (1 + ‖velocity (Z k)‖) :=
      mul_le_mul_of_nonneg_right hu.2 (by positivity)
    have hleC := mul_le_mul_of_nonneg_left hle hC2
    have hleC' : C2 * u * (1 + ‖velocity (Z k)‖) ≤
        C2 * signH row N * (1 + ‖velocity (Z k)‖) := by
      calc C2 * u * (1 + ‖velocity (Z k)‖) =
            C2 * (u * (1 + ‖velocity (Z k)‖)) := by ring
        _ ≤ C2 * (signH row N * (1 + ‖velocity (Z k)‖)) := hleC
        _ = C2 * signH row N * (1 + ‖velocity (Z k)‖) := by ring
    exact h.trans (by linarith)
  · intro u hu
    have h := hsharp.2.1 u hu
    have hle : u * (1 + ‖velocity (Z i)‖) ≤
        signH row N * (1 + ‖velocity (Z i)‖) :=
      mul_le_mul_of_nonneg_right hu.2 (by positivity)
    have hleC := mul_le_mul_of_nonneg_left hle hC2
    have hleC' : C2 * u * (1 + ‖velocity (Z i)‖) ≤
        C2 * signH row N * (1 + ‖velocity (Z i)‖) := by
      calc C2 * u * (1 + ‖velocity (Z i)‖) =
            C2 * (u * (1 + ‖velocity (Z i)‖)) := by ring
        _ ≤ C2 * (signH row N * (1 + ‖velocity (Z i)‖)) := hleC
        _ = C2 * signH row N * (1 + ‖velocity (Z i)‖) := by ring
    exact h.trans (by linarith)
  · intro u hu
    have h := hsharp.2.2 u hu
    have hle : u * (1 + ‖velocity (Z j)‖) ≤
        signH row N * (1 + ‖velocity (Z j)‖) :=
      mul_le_mul_of_nonneg_right hu.2 (by positivity)
    have hleC := mul_le_mul_of_nonneg_left hle hC2
    have hleC' : C2 * u * (1 + ‖velocity (Z j)‖) ≤
        C2 * signH row N * (1 + ‖velocity (Z j)‖) := by
      calc C2 * u * (1 + ‖velocity (Z j)‖) =
            C2 * (u * (1 + ‖velocity (Z j)‖)) := by ring
        _ ≤ C2 * (signH row N * (1 + ‖velocity (Z j)‖)) := hleC
        _ = C2 * signH row N * (1 + ‖velocity (Z j)‖) := by ring
    exact h.trans (by linarith)

end RieszChaos.ProofsB.S10
