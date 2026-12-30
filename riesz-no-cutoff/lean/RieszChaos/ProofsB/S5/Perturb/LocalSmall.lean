module

public import RieszChaos.ProofsB.S5.Perturb.LocalGoodExplicit

/-!
# Eventual smallness of the explicit scaled perturbation `δ`

The explicit local perturbation is
`δ_N = 9 C_1 Dstar_N (C+1) N^{-a_0+κ}`, where `Dstar_N` is bounded on the
eventual region `Kloc < 1/2` by `max (independentScaledDerivBoundExplicit) 4`.
Hence both `δ_N` and `signH * δ_N` tend to zero as `N → ∞`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos.S5Perturb

open RieszChaos

lemma eventually_scaledLocalDstar_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (hf : StrongProfile α T f) (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) {C : ℝ} (_hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop,
      scaledLocalDstar (α := α) (T := T) hf row N C
          (forceOrderOneMajorant α χ hχ row) ≤
        max (independentScaledDerivBoundExplicit (α := α) (T := T) (f := f)
          hf.toBaseProfile) 4 := by
  let FOM : ℝ := forceOrderOneMajorant α χ hχ row
  have hFOM0 : 0 ≤ FOM := forceOrderOneMajorant_nonneg hα hχ row hd
  have hKtend : Tendsto (fun N : ℕ =>
      9 * FOM * ((C + 1) * predictionTarget row N 0)) atTop (𝓝 0) := by
    have h := (tendsto_predictionTarget_zero_zero row hrow).const_mul
      (9 * FOM * (C + 1))
    have h' : (fun N : ℕ => 9 * FOM * (C + 1) * predictionTarget row N 0) =
        fun N : ℕ => 9 * FOM * ((C + 1) * predictionTarget row N 0) := by
      funext N; ring
    rw [← h']
    simpa using h
  have hhalf : ∀ᶠ N : ℕ in atTop,
      9 * FOM * ((C + 1) * predictionTarget row N 0) ≤ 1 / 2 :=
    hKtend.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hhalf] with N hN
  have hden : 1 / 2 ≤ 1 - 9 * FOM * ((C + 1) * predictionTarget row N 0) := by
    linarith
  have hdenpos : 0 < 1 - 9 * FOM * ((C + 1) * predictionTarget row N 0) := by
    linarith
  have hfrac : 2 / (1 - 9 * FOM * ((C + 1) * predictionTarget row N 0)) ≤ 4 := by
    rw [div_le_iff₀ hdenpos]
    linarith
  have hDind : independentScaledDerivBoundExplicit (α := α) (T := T) (f := f)
      hf.toBaseProfile ≤
        max (independentScaledDerivBoundExplicit (α := α) (T := T) (f := f)
          hf.toBaseProfile) 4 := le_max_left _ _
  exact max_le hDind (le_trans hfrac (le_max_right _ _))

lemma tendsto_scaledLocalDelta_zero
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (hf : StrongProfile α T f) (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) {C : ℝ} (hC : 0 ≤ C) :
    Tendsto (fun N : ℕ => scaledLocalDelta (α := α) (T := T) hf row N C
      (forceOrderOneMajorant α χ hχ row)) atTop (𝓝 0) := by
  let FOM : ℝ := forceOrderOneMajorant α χ hχ row
  let Dmax : ℝ := max (independentScaledDerivBoundExplicit (α := α) (T := T)
    (f := f) hf.toBaseProfile) 4
  have hFOM0 : 0 ≤ FOM := forceOrderOneMajorant_nonneg hα hχ row hd
  have hDmax0 : 0 ≤ Dmax := by
    have h0 := independentScaledDerivBoundExplicit_nonneg (α := α) (T := T)
      (f := f) hf.toBaseProfile
    exact le_trans h0 (le_max_left _ _)
  have hDstar_bd := eventually_scaledLocalDstar_le hα hχ hf row hrow hd hC
  have htarget : Tendsto (fun N : ℕ =>
      9 * FOM * Dmax * ((C + 1) * predictionTarget row N 0)) atTop (𝓝 0) := by
    have h := (tendsto_predictionTarget_zero_zero row hrow).const_mul
      (9 * FOM * Dmax * (C + 1))
    have h' : (fun N : ℕ => 9 * FOM * Dmax * (C + 1) * predictionTarget row N 0) =
        fun N : ℕ => 9 * FOM * Dmax * ((C + 1) * predictionTarget row N 0) := by
      funext N; ring
    rw [← h']
    simpa using h
  refine squeeze_zero' ?_ ?_ htarget
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hT0 : 0 ≤ predictionTarget row N 0 :=
      (predictionTarget_pos row hrow hN 0).le
    have hDstar0 : 0 ≤ scaledLocalDstar (α := α) (T := T) hf row N C FOM := by
      have h0 := independentScaledDerivBoundExplicit_nonneg (α := α) (T := T)
        (f := f) hf.toBaseProfile
      exact le_trans h0 (le_max_left _ _)
    dsimp [scaledLocalDelta, FOM]
    positivity
  · filter_upwards [eventually_ge_atTop 1, hDstar_bd] with N hN hDstar
    have hT0 : 0 ≤ predictionTarget row N 0 :=
      (predictionTarget_pos row hrow hN 0).le
    have hmul : 9 * FOM * scaledLocalDstar (α := α) (T := T) hf row N C FOM *
        ((C + 1) * predictionTarget row N 0) ≤
        9 * FOM * Dmax * ((C + 1) * predictionTarget row N 0) := by
      have hcoef0 : 0 ≤ 9 * FOM * ((C + 1) * predictionTarget row N 0) := by
        have hC1 : 0 ≤ C + 1 := by linarith
        positivity
      have hm := mul_le_mul_of_nonneg_left hDstar hcoef0
      calc 9 * FOM * scaledLocalDstar (α := α) (T := T) hf row N C FOM *
            ((C + 1) * predictionTarget row N 0)
          = (9 * FOM * ((C + 1) * predictionTarget row N 0)) *
              scaledLocalDstar (α := α) (T := T) hf row N C FOM := by ring
        _ ≤ (9 * FOM * ((C + 1) * predictionTarget row N 0)) * Dmax := hm
        _ = 9 * FOM * Dmax * ((C + 1) * predictionTarget row N 0) := by ring
    simpa [scaledLocalDelta, FOM, Dmax] using hmul

lemma tendsto_signH_mul_scaledLocalDelta_zero
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (hf : StrongProfile α T f) (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) {C : ℝ} (hC : 0 ≤ C) :
    Tendsto (fun N : ℕ => signH row N * scaledLocalDelta (α := α) (T := T)
      hf row N C (forceOrderOneMajorant α χ hχ row)) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (tendsto_scaledLocalDelta_zero hα hχ hf row hrow hd hC)
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hh0 : 0 ≤ signH row N := (signH_pos'' row hN).le
    have hT0 : 0 ≤ predictionTarget row N 0 :=
      (predictionTarget_pos row hrow hN 0).le
    have hFOM0 : 0 ≤ forceOrderOneMajorant α χ hχ row :=
      forceOrderOneMajorant_nonneg hα hχ row hd
    have hDstar0 : 0 ≤ scaledLocalDstar (α := α) (T := T) hf row N C
        (forceOrderOneMajorant α χ hχ row) := by
      have h0 := independentScaledDerivBoundExplicit_nonneg (α := α) (T := T)
        (f := f) hf.toBaseProfile
      exact le_trans h0 (le_max_left _ _)
    dsimp [scaledLocalDelta]
    positivity
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hh0 : 0 ≤ signH row N := (signH_pos'' row hN).le
    have hh1 : signH row N ≤ 1 := signH_le_one'' row hrow hN
    have hδ0 : 0 ≤ scaledLocalDelta (α := α) (T := T) hf row N C
        (forceOrderOneMajorant α χ hχ row) := by
      have hT0 : 0 ≤ predictionTarget row N 0 :=
        (predictionTarget_pos row hrow hN 0).le
      have hFOM0 : 0 ≤ forceOrderOneMajorant α χ hχ row :=
        forceOrderOneMajorant_nonneg hα hχ row hd
      have hDstar0 : 0 ≤ scaledLocalDstar (α := α) (T := T) hf row N C
          (forceOrderOneMajorant α χ hχ row) := by
        have h0 := independentScaledDerivBoundExplicit_nonneg (α := α) (T := T)
          (f := f) hf.toBaseProfile
        exact le_trans h0 (le_max_left _ _)
      dsimp [scaledLocalDelta]
      positivity
    exact mul_le_of_le_one_left hδ0 hh1

lemma eventually_scaledLocalDelta_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (hf : StrongProfile α T f) (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) {C : ℝ} (hC : 0 ≤ C)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      scaledLocalDelta (α := α) (T := T) hf row N C
        (forceOrderOneMajorant α χ hχ row) ≤ ε :=
  (tendsto_scaledLocalDelta_zero hα hχ hf row hrow hd hC).eventually
    (Iic_mem_nhds hε)

lemma eventually_signH_mul_scaledLocalDelta_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (hf : StrongProfile α T f) (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) {C : ℝ} (hC : 0 ≤ C)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      signH row N * scaledLocalDelta (α := α) (T := T) hf row N C
        (forceOrderOneMajorant α χ hχ row) ≤ ε :=
  (tendsto_signH_mul_scaledLocalDelta_zero hα hχ hf row hrow hd hC).eventually
    (Iic_mem_nhds hε)

end RieszChaos.S5Perturb
