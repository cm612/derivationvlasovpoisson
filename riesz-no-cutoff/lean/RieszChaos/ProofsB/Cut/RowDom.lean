module

public import RieszChaos.ProofsB.Cut.RowPack

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Function

theorem cut_row_term_meas (D : CutTrial) (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (s : ℝ)
    {w : ℝ → ℝ} (hw : Measurable w) (a : CutTreeBlock N) :
    Measurable (cut_row_term D n s w a) := by
  have hl := cut_triple_raw_measurable D n N s hN (cut_triple_symbol_continuous D N hN).measurable
    a.i a.j
  have hm : Measurable (fun p : Config N × ℝ =>
      w p.2 * (cut_raw D n N s a.i a.j p.2 p.1 * cut_row_coeff D a p.1)) :=
    (hw.comp measurable_snd).mul (hl.mul ((cut_row_valid D hN a).2.comp measurable_fst))
  have hi := (hm.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc 0 (signH D.row N)))).measurable
  exact measurable_const.mul hi

theorem cut_row_term_dom (D : CutTrial) (n : ℕ) {N : ℕ} (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ Icc 0 D.T) {w : ℝ → ℝ}
    (hw : ∀ t ∈ Icc 0 (signH D.row N), |w t| ≤ 1) (a : CutTreeBlock N) (Z : Config N) :
    |cut_row_term D n s w a Z| ≤ cut_tree_block_impulse D n N s a Z := by
  have hc := (cut_triple_raw_continuousOn D n N hN s hs _ _ a.pred_ne Z
    (cut_triple_symbol_continuous D N hN)).abs
  have hi := (hc.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
  let V := a.k.elim 1 (fun k => switchS D.row N (Z a.i) (Z k))
  have hv : |cut_row_coeff D a Z| ≤ V := (cut_row_dom D a Z).1
  rw [cut_row_term,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)⁻¹),
    cut_tree_block_impulse,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [cut_triple_abs_visit,intervalIntegral.integral_of_le (signH_pos D.row hN).le,
    ← integral_mul_const]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) (hi.mul_const V) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [abs_mul,abs_mul]
  exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (hw t (Ioc_subset_Icc_self ht))).trans (mul_le_mul_of_nonneg_left hv (abs_nonneg _))

theorem cut_row_marks {N : ℕ} (a : CutTreeBlock N) :
    (cut_tree_block_marks a).card = 2 ∨ (cut_tree_block_marks a).card = 3 := by
  unfold cut_tree_block_marks
  cases he : a.k with
  | none => simp [a.pred_ne]
  | some k =>
    obtain ⟨hi,hj⟩ := a.visit_ne k he
    simp [a.pred_ne,hi.symm,hj.symm]

end RieszChaos.ProofsB
