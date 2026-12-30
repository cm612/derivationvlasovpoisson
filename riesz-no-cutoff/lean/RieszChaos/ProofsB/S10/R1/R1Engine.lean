module

public import RieszChaos.ProofsB.S10.S10Rows
public import RieszChaos.ProofsB.S3.GoodS1Uniform
public import RieszChaos.ProofsB.S3.GoodBounds
public import RieszChaos.ProofsB.S9.MicJExpect
public import RieszChaos.ProofsB.S2.S2StatementsProved
public import RieszChaos.ProofsB.IndAPi
public import RieszChaos.Proofs.BeApplyCent

@[expose] public section
/-!
# S10 r = 1 engine: kernel symmetry, polynomial bounds, measurability and
# product-law Fubini lemmas
-/

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace RieszChaos.ProofsB.S10.R1

open RieszChaos RieszChaos.ProofsB

/-! ## Kernel identities and symmetry -/

lemma predictionJKernel_eq_mul_predictionJAt
    (row : ScalesRow) (N : ℕ) (hN : 1 ≤ N) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z z' : Phase) :
    predictionJKernel row N lval Φ s z z' =
      (N : ℝ) * RieszChaos.predictionJAt 1 row N lval Φ s z z' := by
  unfold predictionJKernel RieszChaos.predictionJAt RieszChaos.predictionJBracket
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  rw [show ((1 : ℝ) / (N : ℝ)) =
      (N : ℝ)⁻¹ by rw [one_div]]
  have h2 : (N : ℝ) * ((N : ℝ)⁻¹ *
      ∫ u in (0 : ℝ)..signH row N,
        (u * predictionM row N lval
            (position (independentRel Φ s u z z'))
            (velocity (independentRel Φ s u z z'))
          + (if ‖position (independentRel Φ s u z z')‖ ≤
                3 * predictionRadius row N lval
                  (velocity (independentRel Φ s u z z'))
             then (1 : ℝ) else 0) /
              (predictionRho row N lval
                  (velocity (independentRel Φ s u z z')) *
                predictionRadius row N lval
                  (velocity (independentRel Φ s u z z')) ^
                    (2 - (row.d : ℝ))))) =
      ∫ u in (0 : ℝ)..signH row N,
        (u * predictionM row N lval
            (position (independentRel Φ s u z z'))
            (velocity (independentRel Φ s u z z'))
          + (if ‖position (independentRel Φ s u z z')‖ ≤
                3 * predictionRadius row N lval
                  (velocity (independentRel Φ s u z z'))
             then (1 : ℝ) else 0) /
              (predictionRho row N lval
                  (velocity (independentRel Φ s u z z')) *
                predictionRadius row N lval
                  (velocity (independentRel Φ s u z z')) ^
                    (2 - (row.d : ℝ)))) := by
    rw [← mul_assoc, mul_inv_cancel₀ hNne, one_mul]
  exact h2.symm

lemma predictionJKernel_comm (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z z' : Phase) :
    predictionJKernel row N lval Φ s z z' =
      predictionJKernel row N lval Φ s z' z := by
  unfold predictionJKernel
  have hneg : ∀ u : ℝ, independentRel Φ s u z' z =
      -independentRel Φ s u z z' := by
    intro u; unfold independentRel; abel
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [hneg u]
  have hp : position (-independentRel Φ s u z z') =
      -position (independentRel Φ s u z z') := rfl
  have hv : velocity (-independentRel Φ s u z z') =
      -velocity (independentRel Φ s u z z') := rfl
  rw [hp, hv, predictionM_neg, predictionRho_neg, predictionRadius_neg, norm_neg]

lemma predictionJKernelOffDiag_comm (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z z' : Phase) :
    predictionJKernelOffDiag row N lval Φ s z z' =
      predictionJKernelOffDiag row N lval Φ s z' z := by
  unfold predictionJKernelOffDiag
  by_cases h : z' = z
  · subst h; simp
  · have h' : z ≠ z' := Ne.symm h
    simp [h, h', predictionJKernel_comm]

/-! ## Deterministic polynomial bounds for the scales and for `J` -/

lemma signB_rpow_le_sq {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N) :
    (signB row N) ^ (-3 + (row.d : ℝ)) ≤ (N : ℝ) ^ (2 : ℝ) := by
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := by positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rcases hrow with rfl | rfl
  · unfold signB lengthScale
    rw [← Real.rpow_mul hN0]
    refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
    norm_num [scalesRowSubcritical]
  · unfold signB lengthScale
    rw [← Real.rpow_mul hN0]
    refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
    norm_num [scalesRowCoulomb]

lemma signBPrime_rpow_le_sq {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N) :
    (signBPrime row N) ^ (-3 + (row.d : ℝ)) ≤ (N : ℝ) ^ (2 : ℝ) := by
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := by positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rcases hrow with rfl | rfl
  · unfold signBPrime lengthScale
    rw [← Real.rpow_mul hN0]
    refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
    norm_num [scalesRowSubcritical]
  · unfold signBPrime lengthScale
    rw [← Real.rpow_mul hN0]
    refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
    norm_num [scalesRowCoulomb]

lemma lval_rpow_le_sq {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : IsS2Radius row N lval) :
    lval ^ (-3 + (row.d : ℝ)) ≤ (N : ℝ) ^ (2 : ℝ) := by
  rcases hl with rfl | rfl
  · exact signB_rpow_le_sq hrow hN
  · exact signBPrime_rpow_le_sq hrow hN

lemma predictionHAt_le_poly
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

lemma predictionJAt_one_le_poly
    {α T : ℝ} {f : ℝ → Phase → ℝ} {flow : IndependentVlasovFlow α T f}
    {row : ScalesRow} (hframe : IsVlasovFrame α T f flow.Φ)
    (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : IsS2Radius row N lval) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (z z' : Phase) :
    RieszChaos.predictionJAt 1 row N lval flow.Φ s z z' ≤ 130 * (N : ℝ) := by
  have hJ := RieszChaos.predictionJAt_le_predictionHAt flow hframe hrow hN
    (C := 1) (by norm_num) hl s hs z z'
  have hH := predictionHAt_le_poly hframe hrow hN hl hs z z'
  nlinarith

lemma predictionJKernel_le_poly
    {α T : ℝ} {f : ℝ → Phase → ℝ} {flow : IndependentVlasovFlow α T f}
    {row : ScalesRow} (hframe : IsVlasovFrame α T f flow.Φ)
    (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : IsS2Radius row N lval) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (z z' : Phase) :
    predictionJKernel row N lval flow.Φ s z z' ≤ 130 * (N : ℝ) ^ 2 := by
  have heq := predictionJKernel_eq_mul_predictionJAt row N hN lval flow.Φ s z z'
  rw [heq]
  have h1 := predictionJAt_one_le_poly hframe hrow hN hl hs z z'
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := by positivity
  have h2 := mul_le_mul_of_nonneg_left h1 hN0
  calc (N : ℝ) * RieszChaos.predictionJAt 1 row N lval flow.Φ s z z'
      ≤ (N : ℝ) * (130 * (N : ℝ)) := h2
    _ = 130 * (N : ℝ) ^ 2 := by ring

lemma predictionJKernelOffDiag_le_poly
    {α T : ℝ} {f : ℝ → Phase → ℝ} {flow : IndependentVlasovFlow α T f}
    {row : ScalesRow} (hframe : IsVlasovFrame α T f flow.Φ)
    (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : IsS2Radius row N lval) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (z z' : Phase) :
    predictionJKernelOffDiag row N lval flow.Φ s z z' ≤ 130 * (N : ℝ) ^ 2 := by
  unfold predictionJKernelOffDiag
  split_ifs
  · positivity
  · exact predictionJKernel_le_poly hframe hrow hN hl hs z z'

lemma predictionJKernel_nonneg_of_signRow {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hlval : IsS2Radius row N lval)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z z' : Phase) :
    0 ≤ predictionJKernel row N lval Φ s z z' := by
  have hlpos : 0 < lval := by
    rcases hlval with rfl | rfl
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  have hlh : lval ≤ signH row N := by
    rcases hlval with rfl | rfl
    · exact signB_le_signH row hrow hN
    · exact signBPrime_le_signH row hrow hN
  have hh0 : 0 ≤ signH row N := (signH_pos' row hN).le
  unfold predictionJKernel
  refine intervalIntegral.integral_nonneg hh0 ?_
  intro u hu
  have hMnn := predictionM_nonneg row hN hlpos
    (position (independentRel Φ s u z z')) (velocity (independentRel Φ s u z z'))
  have h1 : 0 ≤ u * predictionM row N lval
      (position (independentRel Φ s u z z')) (velocity (independentRel Φ s u z z')) :=
    mul_nonneg hu.1 hMnn
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hlpos
  have hρpos : 0 < predictionRho row N lval (velocity (independentRel Φ s u z z')) :=
    predictionRho_pos row N lval _ hθpos
  have hBpos : 0 < predictionRadius row N lval (velocity (independentRel Φ s u z z')) :=
    predictionRadius_pos row hN hlpos _
  have hden : 0 ≤ predictionRho row N lval (velocity (independentRel Φ s u z z')) *
      predictionRadius row N lval (velocity (independentRel Φ s u z z')) ^ (2 - (row.d : ℝ)) :=
    mul_nonneg hρpos.le (Real.rpow_nonneg hBpos.le _)
  have hnum : 0 ≤ (if ‖position (independentRel Φ s u z z')‖ ≤
      3 * predictionRadius row N lval (velocity (independentRel Φ s u z z'))
      then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  exact add_nonneg h1 (div_nonneg hnum hden)

lemma predictionJKernelOffDiag_nonneg_of_signRow {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ}
    (hN : 1 ≤ N) {lval : ℝ} (hlval : IsS2Radius row N lval)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z z' : Phase) :
    0 ≤ predictionJKernelOffDiag row N lval Φ s z z' := by
  unfold predictionJKernelOffDiag
  split_ifs
  · exact le_rfl
  · exact predictionJKernel_nonneg_of_signRow hrow hN hlval Φ s z z'

end RieszChaos.ProofsB.S10.R1
