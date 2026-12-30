module

public import RieszChaos.ProofsB.Cut.RowSums

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Finset

theorem cut_row_pair_split (D : CutTrial) (n N : ℕ) (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ Icc 0 D.T) (i j : Fin N) (hij : i ≠ j) (Z : Config N) :
    (∫ u in (0:ℝ)..signH D.row N, (1 - u / signH D.row N) *
        cutL D.χ D.row (cut_raw D n N) s i j u Z) =
      cut_row_integral D n N s (cut_row_taper D N) i j Z -
      cut_row_integral D n N s (cut_row_gate D N) i j Z * cutSwitch D.χ D.row i j Z := by
  have hc := cut_triple_raw_continuousOn D n N hN s hs i j hij Z
    (cut_triple_symbol_continuous D N hN)
  have hi (w : ℝ → ℝ) (hw : Continuous w) :
      IntegrableOn (fun u => w u * cut_raw D n N s i j u Z) (Ioc 0 (signH D.row N)) volume :=
    (hw.continuousOn.mul hc).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [intervalIntegral.integral_of_le (signH_pos D.row hN).le,cut_row_integral,cut_row_integral,
    ← integral_mul_const,← integral_sub (hi _ (cut_row_taper_cont _ _))
      ((hi _ (cut_row_gate_cont _ _)).mul_const _)]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
  rw [cut_row_gate_eq D hN u hu.1.le]
  unfold cutL cut_row_taper
  ring

noncomputable def cut_row_rest (D : CutTrial) (n N : ℕ) (s : ℝ) (Z : Config N) :=
  (N:ℝ)⁻¹ * ∑ i, ∑ j ∈ univ.filter (i < ·),
    cut_row_integral D n N s (cut_row_gate D N) i j Z *
      ((∑ e ∈ cut_twoVisitFactors i j, cut_twoVisitC D.χ D.row i j Z e) -
        cutSwitch D.χ D.row i j Z)

theorem cut_row_split (D : CutTrial) (n N : ℕ) (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ Icc 0 D.T) (Z : Config N) :
    cut_primitive D n N s Z = cut_row_pure D n N s Z -
      (cut_row_linear D n N s false Z + cut_row_linear D n N s true Z) +
        cut_row_rest D n N s Z := by
  rw [cut_row_pure_sum,cut_row_linear_total,cut_row_rest,← mul_sub,← mul_add]
  simp only [cut_primitive,cutP,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
  rw [cut_row_pair_split D n N hN hs i j (mem_filter.mp hj).2.ne]
  ring

end RieszChaos.ProofsB
