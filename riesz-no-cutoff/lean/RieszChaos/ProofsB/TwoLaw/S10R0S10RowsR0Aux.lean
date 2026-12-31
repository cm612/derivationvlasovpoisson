module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S10.R0.S10RowsR0Aux
public import RieszChaos.ProofsB.TwoLaw.S9MicJDefs

/-! Version for two laws of
`RieszChaos.ProofsB.S10.R0.S10RowsR0Aux`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S10

open RieszChaos

lemma predictionJ_le_predictionHPair_gen {α T : ℝ} {f : ℝ → Phase → ℝ}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} (hframe : IsVlasovFrame α T f flow.Φ)
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hlval : IsS2Radius row N lval)
    (i k : Fin N) (Z : Config N) :
    predictionJ row N lval flow.Φ s i k Z ≤
      65 * predictionHPair row N lval flow.Φ s (Z i) (Z k) := by
  have hlpos : 0 < lval := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  unfold predictionJ
  by_cases hik : i = k
  · simp only [hik, ite_true]
    exact mul_nonneg (by norm_num) (predictionHPair_nonneg row hN hlpos flow.Φ s _ _)
  · simp only [hik, ite_false]
    have h := predictionJAt_le_predictionHAt_gen flow hframe hrow hN (C := 1)
      (by norm_num) hlval s hs (Z i) (Z k)
    simpa [RieszChaos.predictionJAt, predictionJKernel_eq_s9, predictionHAt,
      predictionHPair] using h

lemma predictionJ_le_const_gen {α T : ℝ} {f : ℝ → Phase → ℝ}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} (hframe : IsVlasovFrame α T f flow.Φ)
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hlval : IsS2Radius row N lval)
    (i k : Fin N) (Z : Config N) :
    predictionJ row N lval flow.Φ s i k Z ≤
      65 * (signH row N / (N : ℝ)) *
        (signH row N * (1 + lval ^ (-3 + (row.d : ℝ)))) := by
  have hlpos : 0 < lval := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  have hlh : lval ≤ signH row N := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact signB_le_signH row hrow hN
    · exact signBPrime_le_signH row hrow hN
  have h1 := predictionJ_le_predictionHPair_gen hframe hs row hrow hN hlval i k Z
  have h2 := predictionHPair_le_Mbar row hrow hN hlpos hlh flow.Φ s (Z i) (Z k)
  calc predictionJ row N lval flow.Φ s i k Z
      ≤ 65 * predictionHPair row N lval flow.Φ s (Z i) (Z k) := h1
    _ ≤ 65 * ((signH row N / (N : ℝ)) *
          (signH row N * (1 + lval ^ (-3 + (row.d : ℝ))))) :=
        mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ = 65 * (signH row N / (N : ℝ)) *
          (signH row N * (1 + lval ^ (-3 + (row.d : ℝ)))) := by ring

end RieszChaos.ProofsB.S10
