module

public import RieszChaos.ProofsB.S4.S4Defs
public import RieszChaos.ProofsB.S4.S4GoodDefs

/-!
# Row and omission controls from the good event

`prediction_good_row_bound` and `prediction_good_deriv_row_bound` extract the
row controls of `eq:good` (`PredictionGood`) needed downstream by the sign
estimate; `backgroundPath_omission` and `predictedPath_background_omission`
record the dependence of the predicted background paths on the initial marks.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff

namespace RieszChaos

/-- Row control from the good event: on `PredictionGood`, the row sum
`∑_k H^l_{ik}` is bounded by the target of `eq:good` (the force-process term is
discarded at `u = 0`). -/
theorem prediction_good_row_bound
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {C : ℝ} (hC : 0 ≤ C)
    (flow : IndependentVlasovFlow α T f)
    (s : ℝ) (N : ℕ) (Z : Config N)
    (hgood : PredictionGood C α T f χ flow s N Z)
    (r j : Fin 2) (i j₁ j₂ : Fin N) :
    predictionHSum (signRowOf r) N (predictionRadii (signRowOf r) N j)
        flow.Φ s i j₁ j₂ Z ≤
      C * predictionTarget (signRowOf r) N j := by
  have hgoodAt := hgood r j i j₁ j₂
  unfold PredictionRowGoodAt at hgoodAt
  have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (signH (signRowOf r) N) := by
    refine ⟨le_rfl, ?_⟩
    unfold signH lengthScale
    positivity
  have h0 := hgoodAt 0 h0mem
  have hproc : predictionForceProcess α T χ f (signRowOf r) flow s N
      (predictionRadii (signRowOf r) N j) i j₁ j₂ 0 Z = 0 := by
    simp [predictionForceProcess]
  rw [hproc] at h0
  simpa using h0

/-- Derivative row control on the good event: every `eq:links` weight
`(b'/l)^{j'-1} H^l_{ik}` has row sum at most
`(b'/l)^{j'-1} C predictionTarget`.  For the coarse radius this is a small
power of `N`, for the fine radius it is bounded by `C N^{a_1+κ}`. -/
theorem prediction_good_deriv_row_bound
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {C : ℝ} (hC : 0 ≤ C)
    (flow : IndependentVlasovFlow α T f)
    (s : ℝ) (N : ℕ) (Z : Config N)
    (hgood : PredictionGood C α T f χ flow s N Z)
    (r j : Fin 2) (i j₁ j₂ : Fin N) {j' : ℕ} (hj' : 1 ≤ j') :
    (∑ k ∈ predictionOmitIndex i j₁ j₂,
        (signBPrime (signRowOf r) N / predictionRadii (signRowOf r) N j) ^ (j' - 1) *
          predictionH (signRowOf r) N (predictionRadii (signRowOf r) N j)
            flow.Φ s i k Z) ≤
      (signBPrime (signRowOf r) N / predictionRadii (signRowOf r) N j) ^ (j' - 1) *
        (C * predictionTarget (signRowOf r) N j) := by
  have hsum := prediction_good_row_bound hC flow s N Z hgood r j i j₁ j₂
  have hc : 0 ≤ (signBPrime (signRowOf r) N / predictionRadii (signRowOf r) N j) ^ (j' - 1) := by
    apply pow_nonneg
    unfold predictionRadii
    split_ifs
    · unfold signBPrime signB lengthScale; positivity
    · unfold signBPrime lengthScale; positivity
  have hEq : (∑ k ∈ predictionOmitIndex i j₁ j₂,
        (signBPrime (signRowOf r) N / predictionRadii (signRowOf r) N j) ^ (j' - 1) *
          predictionH (signRowOf r) N (predictionRadii (signRowOf r) N j)
            flow.Φ s i k Z) =
      (signBPrime (signRowOf r) N / predictionRadii (signRowOf r) N j) ^ (j' - 1) *
        predictionHSum (signRowOf r) N (predictionRadii (signRowOf r) N j)
          flow.Φ s i j₁ j₂ Z := by
    unfold predictionHSum
    rw [Finset.mul_sum]
  rw [hEq]
  exact mul_le_mul_of_nonneg_left hsum hc

/-- Omission of the two tested marks for a background particle: for
`k ∈ I = {1,…,N} \ {i,j}`, the `n`-th background path does not depend on the
initial marks `z_i` and `z_j`. -/
theorem backgroundPath_omission
    {α : ℝ} (χ : ℝ → ℝ) (row : ScalesRow)
    {Φ : ℝ → ℝ → Phase → Phase} {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
    {Z Z' : Config N} (hI : ∀ k ∈ predictionIndexSet i j, Z k = Z' k)
    (k : Fin N) (hk : k ∈ predictionIndexSet i j) (u : ℝ) :
    backgroundPath α χ row Φ n s N i j n k u Z =
      backgroundPath α χ row Φ n s N i j n k u Z' :=
  backgroundPath_eq_of_agree χ row hI n k hk u

/-- Omission of the two tested marks for a predicted background particle. -/
theorem predictedPath_background_omission
    {α : ℝ} {χ : ℝ → ℝ} (row : ScalesRow)
    {Φ : ℝ → ℝ → Phase → Phase} {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
    (hij : i ≠ j) {Z Z' : Config N}
    (hI : ∀ k ∈ predictionIndexSet i j, Z k = Z' k)
    {k : Fin N} (hki : k ≠ i) (hkj : k ≠ j) (u : ℝ) :
    predictedPath α χ row Φ n s N i j k u Z =
      predictedPath α χ row Φ n s N i j k u Z' := by
  simp only [predictedPath, dif_pos hij, dif_neg hki, dif_neg hkj]
  exact backgroundPath_eq_of_agree χ row hI n k (mem_predictionIndexSet.mpr ⟨hki, hkj⟩) u

end RieszChaos
