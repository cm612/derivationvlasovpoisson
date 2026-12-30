module

public import RieszChaos.ProofsB.Cut.RowWeights
public import RieszChaos.ProofsB.Cut.TwoVisitSwitch

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter Finset

noncomputable def cut_row_pure (D : CutTrial) (n N : ℕ) (s : ℝ) (Z : Config N) :=
  ∑ a, cut_row_term D n s (cut_row_taper D N) (cut_row_pairs N a) Z

noncomputable def cut_row_linear (D : CutTrial) (n N : ℕ) (s : ℝ) (b : Bool) (Z : Config N) :=
  ∑ a, cut_row_term D n s (cut_row_gate D N) (cut_row_triples N b a) Z

theorem cut_row_pure_sum (D : CutTrial) (n N : ℕ) (s : ℝ) (Z : Config N) :
    cut_row_pure D n N s Z = (N:ℝ)⁻¹ * ∑ i, ∑ j ∈ univ.filter (i < ·),
      cut_row_integral D n N s (cut_row_taper D N) i j Z := by
  unfold cut_row_pure CutRowPair
  simp only [Fintype.sum_sigma,cut_row_term_eq,cut_row_pairs,Function.Embedding.coeFn_mk,
    cut_row_coeff,Option.elim_none,mul_one,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_coe_sort (univ.filter (i < ·))]

theorem cut_row_linear_sum (D : CutTrial) (n N : ℕ) (s : ℝ) (b : Bool) (Z : Config N) :
    cut_row_linear D n N s b Z = (N:ℝ)⁻¹ * ∑ i, ∑ j ∈ univ.filter (i < ·),
      cut_row_integral D n N s (cut_row_gate D N) i j Z *
        ∑ k ∈ predictionIndexSet i j, cut_twoVisitC D.χ D.row i j Z (k,b) := by
  unfold cut_row_linear CutRowTriple
  simp only [Fintype.sum_sigma,cut_row_term_eq,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_coe_sort (univ.filter (i < ·))]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_coe_sort (predictionIndexSet i j)]
  refine sum_congr rfl fun k _ => ?_
  cases b
  · rfl
  · have he : cut_row_integral D n N s (cut_row_gate D N) j i Z =
        cut_row_integral D n N s (cut_row_gate D N) i j Z := by
      simp only [cut_row_integral,cut_triple_raw_symm D n N s j i]
    change (N:ℝ)⁻¹ * (cut_row_integral D n N s (cut_row_gate D N) j i Z *
      switchC D.χ D.row N (Z j) (Z k)) = _
    rw [he]
    rfl

theorem cut_row_linear_total (D : CutTrial) (n N : ℕ) (s : ℝ) (Z : Config N) :
    cut_row_linear D n N s false Z + cut_row_linear D n N s true Z =
      (N:ℝ)⁻¹ * ∑ i, ∑ j ∈ univ.filter (i < ·),
        cut_row_integral D n N s (cut_row_gate D N) i j Z *
          ∑ e ∈ cut_twoVisitFactors i j, cut_twoVisitC D.χ D.row i j Z e := by
  rw [cut_row_linear_sum,cut_row_linear_sum,← mul_add]
  simp only [cut_twoVisitFactors,Finset.sum_product,Fintype.sum_bool,Finset.sum_add_distrib,
    mul_add]
  rw [add_comm]

end RieszChaos.ProofsB
