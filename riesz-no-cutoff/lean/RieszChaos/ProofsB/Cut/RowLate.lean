module

public import RieszChaos.ProofsB.Cut.RowSplit
public import RieszChaos.ProofsB.Cut.TwoVisitBlock

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter Finset

noncomputable def cut_row_late (D : CutTrial) (n N : ℕ) (s : ℝ) (i j : Fin N) (Z : Config N) :=
  ∫ u in Ioc (20 * signm D.row N) (signH D.row N), |cut_raw D n N s i j u Z|

theorem cut_row_late_bound (D : CutTrial) (n N : ℕ) (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ Icc 0 D.T) (i j : Fin N) (hij : i ≠ j) (Z : Config N) :
    |cut_row_integral D n N s (cut_row_gate D N) i j Z| ≤ cut_row_late D n N s i j Z := by
  let a := 20 * signm D.row N
  let h := signH D.row N
  have ha : 0 < a := mul_pos (by norm_num) (signm_pos _ hN)
  have hsub : Ioc a h ⊆ Ioc 0 h := Ioc_subset_Ioc_left ha.le
  let f := fun u => cut_row_gate D N u * cut_raw D n N s i j u Z
  have he : (∫ u in Ioc 0 h, f u) = ∫ u in Ioc a h, f u := by
    conv_rhs => rw [← Set.inter_eq_self_of_subset_right hsub,← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    by_cases ha' : a < u
    · rw [indicator_of_mem (show u ∈ Ioc a h from ⟨ha',hu.2⟩)]
    rw [indicator_of_notMem (show u ∉ Ioc a h from fun H => ha' H.1)]
    have hx : cutEta D.χ D.row N u = 0 := by
      rw [cutEta,D.hχ.eq_one _ (div_nonneg hu.1.le ha.le)
        ((div_le_one ha).mpr (le_of_not_gt ha')),sub_self]
    simp [f,cut_row_gate_eq D hN u hu.1.le,hx]
  have hc := (cut_triple_raw_continuousOn D n N hN s hs i j hij Z
    (cut_triple_symbol_continuous D N hN)).abs
  have hi := (hc.integrableOn_Icc (μ := volume)).mono_set (hsub.trans Ioc_subset_Icc_self)
  change |∫ u in Ioc 0 h, f u| ≤ _
  rw [he]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) hi ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  unfold f
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (cut_row_gate_bound D hN u
    (Ioc_subset_Icc_self (hsub hu)))

end RieszChaos.ProofsB
