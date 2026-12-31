module
public import RieszChaos.ProofsB.Cut.PathCases

public import RieszChaos.ProofsB.Cut.TriActualCases
public import RieszChaos.ProofsB.Cut.TriMixedTest
public import RieszChaos.ProofsB.Cut.ForestActual

@[expose] public section
namespace RieszChaos.ProofsB
open Filter Set MeasureTheory
open scoped ENNReal

theorem cut_path_tube_geometry (D : CutTrial) (hg : SgcPath D.α D.T D.g)
    {n : ℕ} (hn : 0 < n) :
    ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T,
      ∀ u ∈ Icc (20 * signm D.row N) (signH D.row N),
      ∀ (i j k : Fin N) (Z : Config N), i ≠ j → k ∈ predictionIndexSet i j →
      Z ∈ cut_chart_good D s N →
      ∀ V ≥ 0, (∀ a b : Fin N, ‖velocity (Z a) - velocity (Z b)‖ ≤ V) →
      cut_forest_actual D n N s j i (some u) Z ≠ 0 →
      cut_forest_actual D n N s k i none Z ≠ 0 →
      ENNReal.ofReal (switchS D.row N (Z j) (Z k)) ≤
        cut_tri_mixed_test D.row N (2 * (C * (1 + V)) + 1) 6 V
          (Z i,velocity (Z j),velocity (Z k)) := by
  obtain ⟨C,hC,H⟩ := cut_path_tri_actual_cases D hg hn
  refine ⟨C,hC,?_⟩
  filter_upwards [H,eventually_ge_atTop (1 : ℕ)] with N H hN
  intro s hs u hu i j k Z hij hk hZ V hV hv hf hw
  have hx : cut_raw D n N s i j u Z ≠ 0 := by
    intro hz
    simp [cut_forest_actual, cut_triple_raw_symm D n N s j i, hz] at hf
  have hone (a b : Phase) (h : ENNReal.ofReal (switchS D.row N a b) ≠ 0) :
      switchS D.row N a b = 1 := by
    unfold switchS at h ⊢
    split
    · rfl
    · rename_i he; simp [he] at h
  have hy : switchS D.row N (Z i) (Z k) = 1 :=
    (cut_forest_switch_symm _ _ _ _).trans (hone _ _ hw)
  by_cases hz : ENNReal.ofReal (switchS D.row N (Z j) (Z k)) = 0
  · exact hz.le.trans bot_le
  have hw' := hone _ _ hz
  obtain ⟨t,ht⟩ := (H s hs u hu u hu i j k Z hij hk hZ V hV hv).2.2 hx hy hw'
  rw [hw', ENNReal.ofReal_one]
  unfold cut_tri_mixed_test
  dsimp only
  rw [ite_eq_left (hv i k)]
  refine le_of_eq (cut_tri_root_test_one _ _ _ _ _ (hv j k) ⟨t,?_⟩).symm
  have hpos : 0 < signRstar D.row N / signm D.row N + signH D.row N ^ 2 :=
    add_pos_of_pos_of_nonneg (div_pos (signRstar_pos _ hN) (signm_pos _ hN)) (sq_nonneg _)
  dsimp only at *
  linarith only [ht,hpos]

end RieszChaos.ProofsB
