module

public import RieszChaos.ProofsB.Cut.TwoVisitBlock
public import RieszChaos.ProofsB.Cut.TwoVisitCount

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped ENNReal BigOperators

/-- Conditional mean estimate with the unsigned tree and triangle costs as inputs. -/
theorem cut_twoVisit_mean {N : ℕ} {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (row : ScalesRow) (Z : X → Config N) (L E : Fin N → Fin N → X → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (A B : ℝ≥0∞)
    (hE : ∀ i j x, i < j → |E i j x| ≤ C *
      (|L i j x| * cut_twoVisitPairs (cut_twoVisitFactors i j) (cut_twoVisitS row i j (Z x))))
    (hm : ∀ i j k l, Measurable (fun x =>
      ENNReal.ofReal (|L i j x| * cut_twoVisitBlock row i j k l (Z x))))
    (htree : ∀ (i j k l : Fin N), i < j → k ∈ predictionIndexSet i j →
      l ∈ predictionIndexSet i j → k ≠ l →
      (∫⁻ x, ENNReal.ofReal (|L i j x| * cut_twoVisitBlock row i j k l (Z x)) ∂ν) ≤ A)
    (htriangle : ∀ (i j k : Fin N), i < j → k ∈ predictionIndexSet i j →
      (∫⁻ x, ENNReal.ofReal (|L i j x| * cut_twoVisitBlock row i j k k (Z x)) ∂ν) ≤ B) :
    (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), ∫⁻ x, ENNReal.ofReal |E i j x| ∂ν) ≤
      ENNReal.ofReal C * ((N : ℝ≥0∞) ^ 4 * A + (N : ℝ≥0∞) ^ 3 * B) := by
  let F (i j k l : Fin N) (x : X) :=
    ENNReal.ofReal (|L i j x| * cut_twoVisitBlock row i j k l (Z x))
  have hp (i j : Fin N) (hij : i < j) :
      (∫⁻ x, ENNReal.ofReal |E i j x| ∂ν) ≤ ENNReal.ofReal C *
        ∑ k ∈ predictionIndexSet i j, ∑ l ∈ predictionIndexSet i j, ∫⁻ x, F i j k l x ∂ν := by
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal C *
          (∑ k ∈ predictionIndexSet i j, ∑ l ∈ predictionIndexSet i j, F i j k l x) ∂ν := by
        apply lintegral_mono
        intro x
        have he := ENNReal.ofReal_le_ofReal (hE i j x hij)
        rwa [ENNReal.ofReal_mul hC, cut_twoVisit_block_ofReal row i j (Z x) (abs_nonneg _)] at he
      _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rw [lintegral_finsetSum _ (fun k _ => Finset.measurable_fun_sum _ (fun l _ => hm i j k l))]
        congr 1
        exact Finset.sum_congr rfl fun k _ => lintegral_finsetSum _ fun l _ => hm i j k l
  calc
    _ ≤ ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), ENNReal.ofReal C *
        ∑ k ∈ predictionIndexSet i j, ∑ l ∈ predictionIndexSet i j, ∫⁻ x, F i j k l x ∂ν :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => hp i j (Finset.mem_filter.mp hj).2
    _ = ENNReal.ofReal C *
        ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
          ∑ k ∈ predictionIndexSet i j, ∑ l ∈ predictionIndexSet i j, ∫⁻ x, F i j k l x ∂ν := by
      simp_rw [Finset.mul_sum]
    _ ≤ _ := by
      gcongr
      exact cut_twoVisit_count _ A B htree htriangle

end RieszChaos.ProofsB
