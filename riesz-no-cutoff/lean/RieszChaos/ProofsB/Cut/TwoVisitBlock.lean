module

public import RieszChaos.ProofsB.Cut.TwoVisitGrouping

@[expose] public section
namespace RieszChaos.ProofsB

open scoped ENNReal BigOperators

noncomputable def cut_twoVisitBlock (row : ScalesRow) {N : ℕ}
    (i j k l : Fin N) (Z : Config N) : ℝ :=
  ∑ b : Bool, ∑ c : Bool, if (l,c) = (k,b) then 0 else
    cut_twoVisitS row i j Z (k,b) * cut_twoVisitS row i j Z (l,c)

theorem cut_twoVisit_block_nonneg (row : ScalesRow) {N : ℕ}
    (i j k l : Fin N) (Z : Config N) : 0 ≤ cut_twoVisitBlock row i j k l Z := by
  unfold cut_twoVisitBlock
  refine Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => ?_
  split
  · exact le_rfl
  · apply mul_nonneg <;> unfold cut_twoVisitS switchS <;> split <;> norm_num

theorem cut_twoVisit_block_split (row : ScalesRow) {N : ℕ} (i j : Fin N)
    (Z : Config N) :
    cut_twoVisitPairs (cut_twoVisitFactors i j) (cut_twoVisitS row i j Z) =
      ∑ k ∈ predictionIndexSet i j, ∑ l ∈ predictionIndexSet i j, cut_twoVisitBlock row i j k l Z :=
  cut_twoVisit_group i j _

theorem cut_twoVisit_block_ofReal (row : ScalesRow) {N : ℕ} (i j : Fin N)
    (Z : Config N) {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal (x * cut_twoVisitPairs (cut_twoVisitFactors i j) (cut_twoVisitS row i j Z)) =
      ∑ k ∈ predictionIndexSet i j, ∑ l ∈ predictionIndexSet i j,
        ENNReal.ofReal (x * cut_twoVisitBlock row i j k l Z) := by
  rw [cut_twoVisit_block_split]
  simp only [Finset.mul_sum]
  rw [ENNReal.ofReal_sum_of_nonneg fun k _ => Finset.sum_nonneg fun l _ =>
    mul_nonneg hx (cut_twoVisit_block_nonneg row i j k l Z)]
  exact Finset.sum_congr rfl fun k _ => ENNReal.ofReal_sum_of_nonneg fun l _ =>
    mul_nonneg hx (cut_twoVisit_block_nonneg row i j k l Z)

end RieszChaos.ProofsB
