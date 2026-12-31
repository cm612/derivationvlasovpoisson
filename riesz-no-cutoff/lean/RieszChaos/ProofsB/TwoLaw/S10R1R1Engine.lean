module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S10.R1.R1Engine
public import RieszChaos.ProofsB.TwoLaw.S9MicJDefs

/-! Version for two laws of
`RieszChaos.ProofsB.S10.R1.R1Engine`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S10.R1

open RieszChaos RieszChaos.ProofsB

lemma predictionHAt_le_poly_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} {flow : IndependentVlasovFlow α T f}
    {row : ScalesRow} (hframe : IsVlasovFrame α T f flow.Φ)
    (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : IsS2Radius row N lval) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (z z' : Phase) :
    predictionHAt row N lval flow.Φ s z z' ≤ 2 * (N : ℝ) := by
  have hlpos : 0 < lval := by
    rcases hl with rfl | rfl
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  have hlh : lval ≤ signH row N := by
    rcases hl with rfl | rfl
    · exact signB_le_signH row hrow hN
    · exact signBPrime_le_signH row hrow hN
  have hh0 : 0 ≤ signH row N := (signH_pos' row hN).le
  have hh1 : signH row N ≤ 1 := signH_le_one' row hrow hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hH : predictionHAt row N lval flow.Φ s z z' = predictionHPair row N lval flow.Φ s z z' := rfl
  rw [hH]
  have hpair := predictionHPair_le_Mbar row hrow hN hlpos hlh flow.Φ s z z'
  have hMbar : (1 : ℝ) + lval ^ (-3 + (row.d : ℝ)) ≤ 1 + (N : ℝ) ^ (2 : ℝ) := by
    linarith [lval_rpow_le_sq hrow hN hl]
  have hmul : (signH row N / (N : ℝ)) *
        (signH row N * (1 + lval ^ (-3 + (row.d : ℝ)))) ≤
      (signH row N / (N : ℝ)) *
        (signH row N * (1 + (N : ℝ) ^ (2 : ℝ))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMbar hh0) (by positivity)
  have hpair2 : predictionHPair row N lval flow.Φ s z z' ≤
      (signH row N / (N : ℝ)) * (signH row N * (1 + (N : ℝ) ^ (2 : ℝ))) := by
    calc predictionHPair row N lval flow.Φ s z z'
        ≤ signH row N / (N : ℝ) * (signH row N * (1 + lval ^ (-3 + (row.d : ℝ)))) := hpair
      _ ≤ signH row N / (N : ℝ) * (signH row N * (1 + (N : ℝ) ^ (2 : ℝ))) := hmul
  have hhN : signH row N / (N : ℝ) ≤ 1 / (N : ℝ) :=
    div_le_div_of_nonneg_right hh1 hNpos.le
  have h1 : signH row N * (1 + (N : ℝ) ^ (2 : ℝ)) ≤ 1 + (N : ℝ) ^ (2 : ℝ) := by
    have := mul_le_of_le_one_left (by positivity : (0 : ℝ) ≤ 1 + (N : ℝ) ^ (2 : ℝ)) hh1
    simpa using this
  have h2 : (signH row N / (N : ℝ)) * (signH row N * (1 + (N : ℝ) ^ (2 : ℝ)))
      ≤ (1 / (N : ℝ)) * (1 + (N : ℝ) ^ (2 : ℝ)) := by
    exact mul_le_mul hhN h1 (by positivity) (by positivity)
  have h3 : (1 / (N : ℝ)) * (1 + (N : ℝ) ^ (2 : ℝ)) ≤ 2 * (N : ℝ) := by
    have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hNsq : (1 : ℝ) + (N : ℝ) ^ (2 : ℝ) ≤ 2 * (N : ℝ) ^ 2 := by
      rw [Real.rpow_two]
      nlinarith [hNge1, hNpos]
    have hmul : (1 / (N : ℝ)) * (1 + (N : ℝ) ^ (2 : ℝ)) ≤ (1 / (N : ℝ)) * (2 * (N : ℝ) ^ 2) := by
      exact mul_le_mul_of_nonneg_left hNsq (by positivity)
    have hsimp : (1 / (N : ℝ)) * (2 * (N : ℝ) ^ 2) = 2 * (N : ℝ) := by
      have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
      field_simp [hNne]
    linarith
  linarith [hpair2, h2, h3]

lemma predictionJAt_one_le_poly_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} {flow : IndependentVlasovFlow α T f}
    {row : ScalesRow} (hframe : IsVlasovFrame α T f flow.Φ)
    (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : IsS2Radius row N lval) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (z z' : Phase) :
    RieszChaos.predictionJAt 1 row N lval flow.Φ s z z' ≤ 130 * (N : ℝ) := by
  have hJ := RieszChaos.predictionJAt_le_predictionHAt_gen flow hframe hrow hN
    (C := 1) (by norm_num) hl s hs z z'
  have hH := predictionHAt_le_poly_gen hframe hrow hN hl hs z z'
  nlinarith

lemma predictionJKernel_le_poly_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} {flow : IndependentVlasovFlow α T f}
    {row : ScalesRow} (hframe : IsVlasovFrame α T f flow.Φ)
    (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : IsS2Radius row N lval) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (z z' : Phase) :
    predictionJKernel row N lval flow.Φ s z z' ≤ 130 * (N : ℝ) ^ 2 := by
  have heq := predictionJKernel_eq_mul_predictionJAt row N hN lval flow.Φ s z z'
  rw [heq]
  have h1 := predictionJAt_one_le_poly_gen hframe hrow hN hl hs z z'
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := by positivity
  have h2 := mul_le_mul_of_nonneg_left h1 hN0
  calc (N : ℝ) * RieszChaos.predictionJAt 1 row N lval flow.Φ s z z'
      ≤ (N : ℝ) * (130 * (N : ℝ)) := h2
    _ = 130 * (N : ℝ) ^ 2 := by ring

lemma predictionJKernelOffDiag_le_poly_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} {flow : IndependentVlasovFlow α T f}
    {row : ScalesRow} (hframe : IsVlasovFrame α T f flow.Φ)
    (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : IsS2Radius row N lval) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (z z' : Phase) :
    predictionJKernelOffDiag row N lval flow.Φ s z z' ≤ 130 * (N : ℝ) ^ 2 := by
  unfold predictionJKernelOffDiag
  split_ifs
  · positivity
  · exact predictionJKernel_le_poly_gen hframe hrow hN hl hs z z'

end RieszChaos.ProofsB.S10.R1
