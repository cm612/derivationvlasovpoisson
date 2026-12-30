module

public import RieszChaos.ProofsB.S4.S4GoodDefs
public import RieszChaos.ProofsB.S4.S4Aux
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# G1: the three `eq:links` link weights of `lem:sign`

TeX 1736–1740: two initial labels `k, p'` are joined by an edge of weight
`H_{kp'}`, `H'_{kp'}/D` or `D H_{kp'}`, where `H = H^b`, `H' = H^{b'}`
and `D = N^{a₁ + 2κ}`.  All three weights are nonnegative on the good event
and have small row sums by `eq:good` (the official hypothesis
`PredictionGood`).

This module defines the combined link weight used by the graph-majorant
calculus of `GraphMajorant.lean` and proves its nonnegativity and its row-sum
bound directly from `PredictionRowGoodAt`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators

namespace RieszChaos.ProofsB.G

open RieszChaos

/-- `D = N^{a₁ + 2κ}` of TeX 1445, for a fixed scale row. -/
noncomputable def linkD (row : ScalesRow) (N : ℕ) : ℝ :=
  (N : ℝ) ^ (predictionA1 row + 2 * predictionKappa)

/-- The coarse `H = H^b` weight between two initial labels. -/
noncomputable def linkH (row : ScalesRow) (N : ℕ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (Z : Config N) (i k : Fin N) : ℝ :=
  predictionH row N (signB row N) Φ s i k Z

/-- The fine `H' = H^{b'}` weight between two initial labels. -/
noncomputable def linkHPrime (row : ScalesRow) (N : ℕ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (Z : Config N) (i k : Fin N) : ℝ :=
  predictionH row N (signBPrime row N) Φ s i k Z

/-- The three weights `H`, `H'/D`, `D H` of TeX 1736–1738, summed. -/
noncomputable def linkWeight (row : ScalesRow) (N : ℕ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (Z : Config N) (i k : Fin N) : ℝ :=
  linkH row N Φ s Z i k + linkHPrime row N Φ s Z i k / linkD row N +
    linkD row N * linkH row N Φ s Z i k

lemma linkH_nonneg (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (Z : Config N) (i k : Fin N) :
    0 ≤ linkH row N Φ s Z i k := by
  unfold linkH predictionH
  have hh : 0 ≤ signH row N := (signH_pos' row hN).le
  have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  refine mul_nonneg (div_nonneg hh hN0) ?_
  refine intervalIntegral.integral_nonneg (signH_pos' row hN).le ?_
  intro u _
  have hl : 0 < signB row N := signB_pos' row hN
  have hM := predictionM_ge_one row hN hl
    (position (independentRel Φ s u (Z i) (Z k)))
    (velocity (independentRel Φ s u (Z i) (Z k)))
  simpa [predictionMAt] using (le_trans zero_le_one hM)

lemma linkHPrime_nonneg (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (Z : Config N) (i k : Fin N) :
    0 ≤ linkHPrime row N Φ s Z i k := by
  unfold linkHPrime predictionH
  have hh : 0 ≤ signH row N := (signH_pos' row hN).le
  have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  refine mul_nonneg (div_nonneg hh hN0) ?_
  refine intervalIntegral.integral_nonneg (signH_pos' row hN).le ?_
  intro u _
  have hl : 0 < signBPrime row N := signBPrime_pos' row hN
  have hM := predictionM_ge_one row hN hl
    (position (independentRel Φ s u (Z i) (Z k)))
    (velocity (independentRel Φ s u (Z i) (Z k)))
  simpa [predictionMAt] using (le_trans zero_le_one hM)

lemma linkD_pos (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) : 0 < linkD row N := by
  unfold linkD
  exact Real.rpow_pos_of_pos (by exact_mod_cast hN) _

lemma linkWeight_nonneg (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (Z : Config N) (i k : Fin N) :
    0 ≤ linkWeight row N Φ s Z i k := by
  unfold linkWeight
  have h1 := linkH_nonneg row hN Φ s Z i k
  have h2 := linkHPrime_nonneg row hN Φ s Z i k
  have hD := (linkD_pos row hN).le
  exact add_nonneg (add_nonneg h1 (div_nonneg h2 hD)) (mul_nonneg hD h1)

/-- `eq:good` at offset `u = 0` gives a bound for the row sum
`∑_k H^l_{ik}` (the force-process term is nonnegative). -/
lemma predictionHSum_le_of_rowGood
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} (hN : 1 ≤ N)
    {C : ℝ} {j : Fin 2} {i j₁ j₂ : Fin N} {Z : Config N}
    (hgood : PredictionRowGoodAt C α T f χ row flow s N j i j₁ j₂ Z) :
    predictionHSum row N (predictionRadii row N j) flow.Φ s i j₁ j₂ Z ≤
      C * predictionTarget row N j := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (signH row N) :=
    ⟨le_rfl, (signH_pos' row hN).le⟩
  have h := hgood 0 h0
  have hlval : 0 < predictionRadii row N j := by
    unfold predictionRadii
    split_ifs
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  have hnn : 0 ≤ (signH row N / predictionRadii row N j) *
      ‖predictionForceProcess α T χ f row flow s N (predictionRadii row N j)
        i j₁ j₂ 0 Z‖ :=
    mul_nonneg (div_nonneg (signH_pos' row hN).le hlval.le) (norm_nonneg _)
  linarith

lemma predictionHSum_coarse_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} (hN : 1 ≤ N)
    {C : ℝ} {i j₁ j₂ : Fin N} {Z : Config N}
    (hgood : PredictionRowGoodAt C α T f χ row flow s N 0 i j₁ j₂ Z) :
    predictionHSum row N (signB row N) flow.Φ s i j₁ j₂ Z ≤
      C * predictionTarget row N 0 := by
  have h := predictionHSum_le_of_rowGood (j := 0) hN hgood
  simpa [predictionRadii_zero] using h

lemma predictionHSum_fine_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} (hN : 1 ≤ N)
    {C : ℝ} {i j₁ j₂ : Fin N} {Z : Config N}
    (hgood : PredictionRowGoodAt C α T f χ row flow s N 1 i j₁ j₂ Z) :
    predictionHSum row N (signBPrime row N) flow.Φ s i j₁ j₂ Z ≤
      C * predictionTarget row N 1 := by
  have h := predictionHSum_le_of_rowGood (j := 1) hN hgood
  simpa [predictionRadii_one] using h

/-- **Row-sum bound for the three `eq:links` weights on the good event**
(TeX 1736–1740, from `eq:good`). -/
theorem linkWeight_rowSum_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} (hN : 1 ≤ N)
    {C : ℝ} {i j₁ j₂ : Fin N} {Z : Config N}
    (hgood : PredictionGood C α T f χ flow s N Z)
    (hrow : IsSignScaleRow row) :
    ∑ l ∈ predictionOmitIndex i j₁ j₂,
        linkWeight row N flow.Φ s Z i l ≤
      C * (predictionTarget row N 0 + predictionTarget row N 1 / linkD row N +
        linkD row N * predictionTarget row N 0) := by
  obtain ⟨r, hr⟩ := isSignScaleRow_iff_exists.mp hrow
  have hc : PredictionRowGoodAt C α T f χ row flow s N 0 i j₁ j₂ Z := by
    have := hgood r 0 i j₁ j₂
    simpa [hr] using this
  have hf : PredictionRowGoodAt C α T f χ row flow s N 1 i j₁ j₂ Z := by
    have := hgood r 1 i j₁ j₂
    simpa [hr] using this
  have hc' := predictionHSum_coarse_le hN hc
  have hf' := predictionHSum_fine_le hN hf
  have hD : 0 < linkD row N := linkD_pos row hN
  have hcard : ∑ l ∈ predictionOmitIndex i j₁ j₂,
        linkWeight row N flow.Φ s Z i l =
      predictionHSum row N (signB row N) flow.Φ s i j₁ j₂ Z +
        predictionHSum row N (signBPrime row N) flow.Φ s i j₁ j₂ Z / linkD row N +
        linkD row N * predictionHSum row N (signB row N) flow.Φ s i j₁ j₂ Z := by
    simp [Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum,
      linkWeight, linkH, linkHPrime, predictionHSum]
  rw [hcard]
  have hdiv : predictionHSum row N (signBPrime row N) flow.Φ s i j₁ j₂ Z / linkD row N ≤
      (C * predictionTarget row N 1) / linkD row N :=
    div_le_div_of_nonneg_right hf' hD.le
  have hmul : linkD row N * predictionHSum row N (signB row N) flow.Φ s i j₁ j₂ Z ≤
      linkD row N * (C * predictionTarget row N 0) :=
    mul_le_mul_of_nonneg_left hc' hD.le
  calc predictionHSum row N (signB row N) flow.Φ s i j₁ j₂ Z +
        predictionHSum row N (signBPrime row N) flow.Φ s i j₁ j₂ Z / linkD row N +
        linkD row N * predictionHSum row N (signB row N) flow.Φ s i j₁ j₂ Z
      ≤ C * predictionTarget row N 0 + (C * predictionTarget row N 1) / linkD row N +
          linkD row N * (C * predictionTarget row N 0) := by
        exact add_le_add (add_le_add hc' hdiv) hmul
    _ = C * (predictionTarget row N 0 + predictionTarget row N 1 / linkD row N +
          linkD row N * predictionTarget row N 0) := by ring

end RieszChaos.ProofsB.G
