module

public import RieszChaos.ProofsB.Cut.TwoVisitScale

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped ENNReal BigOperators

/-- The product law and the late-time window in the two-visit estimate. -/
noncomputable def cut_twoVisitLaw (f : ℝ → Phase → ℝ) (s : ℝ) (row : ScalesRow) (N : ℕ) :
    Measure (ℝ × Config N) :=
  (volume.restrict (Ioc (20 * signm row N) (signH row N))).prod (productLaw f s N)

/-- Conditional `eq:twovis`, with time-integrated unsigned tree and triangle
estimates for the two visit factors. The absolute value is taken before both
integrations, so the estimate also bounds the first norm of the signed sum. -/
theorem cut_twoVisit_estimate (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    (f : ℝ → Phase → ℝ) (s : ℝ) (L E : Fin N → Fin N → (ℝ × Config N) → ℝ)
    {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hm : ∀ i j k l, Measurable (fun x : ℝ × Config N =>
      ENNReal.ofReal (|L i j x| * cut_twoVisitBlock row i j k l x.2))) :
    let h := signH row N
    let m := signm row N
    let b := signB row N
    let R := signRstar row N
    let d := (row.d : ℝ)
    let M := signM row N
    let D := cut_twoVisitTriangle row N
    let ν := cut_twoVisitLaw f s row N
    (∀ i j x, i < j → |E i j x| ≤ C *
      (|L i j x| * cut_twoVisitPairs (cut_twoVisitFactors i j) (cut_twoVisitS row i j x.2))) →
    (∀ (i j k l : Fin N), i < j → k ∈ predictionIndexSet i j →
      l ∈ predictionIndexSet i j → k ≠ l →
      (∫⁻ x, ENNReal.ofReal (|L i j x| * cut_twoVisitBlock row i j k l x.2) ∂ν) ≤
        ENNReal.ofReal (K * h * R ^ (1 + d) * M ^ 2)) →
    (∀ (i j k : Fin N), i < j → k ∈ predictionIndexSet i j →
      (∫⁻ x, ENNReal.ofReal (|L i j x| * cut_twoVisitBlock row i j k k x.2) ∂ν) ≤
        ENNReal.ofReal (K * h * R ^ (1 + d) * M * D)) →
    ENNReal.ofReal (((N : ℝ) * m)⁻¹) *
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), ∫⁻ x, ENNReal.ofReal |E i j x| ∂ν) ≤
      ENNReal.ofReal (C * K * ((N : ℝ) ^ 3 * h * m * R ^ (1 + d) * b ^ 4 +
        (N : ℝ) ^ 2 * h * R ^ (1 + d) * b ^ 2 * D)) := by
  dsimp only
  intro hE htree htriangle
  rw [← cut_twoVisit_normalization row hN hC hK]
  exact mul_le_mul_right (cut_twoVisit_mean _ row Prod.snd L E hC _ _ hE hm htree htriangle) _

end RieszChaos.ProofsB
