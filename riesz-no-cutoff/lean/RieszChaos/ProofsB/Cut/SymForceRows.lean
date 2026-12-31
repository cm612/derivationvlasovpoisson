module
public import RieszChaos.ProofsB.Cut.SymMidJetsRows
public import RieszChaos.ProofsB.Cut.SymShiftSmall
public import RieszChaos.ProofsB.Cut.SymShiftMutual
public import RieszChaos.ProofsB.Cut.SymShiftDA
public import RieszChaos.ProofsB.Cut.SymShiftMarked

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Filter Set

theorem cut_sym_force_rows (D : CutTrial) (R : ℕ → ℝ) (h : cut_sym_data D R)
    (hfix : cut_sym_fixed D R)
    (hb : cut_sym_M3_base_rows (K:=cut_coul_midpoint_window) expScalesCoulomb D R)
    (hm : ∀ b, cut_sym_M3_marked_rows (K:=cut_coul_midpoint_window) expScalesCoulomb D R b) :
    cut_sym_shift_part D R 3 ∧ (∀ b : Bool, cut_sym_shift_part D R (if b then 7 else 6)) ∧
      cut_sym_shift_part D R 8 ∧ ∀ b : Bool, cut_sym_shift_part D R (if b then 10 else 9) := by
  let hsc : ShellMidScaleData cut_coul_midpoint_window expScalesCoulomb := shellMidScaleDataCoulomb
  have hd : ∀ z∈cut_coul_midpoint_window, (expScalesCoulomb z).d ≤ 2-2 := by
    intro z _
    change (0:ℝ) ≤ 2-2
    norm_num
  refine ⟨cut_sym_uniform_E2_DA D R h hfix hsc hd ?_,
    fun b => cut_sym_uniform_E2_marked D R h hfix hsc hd b (hm b),
    cut_sym_uniform_E2_mutual D R h hfix hsc hd ?_,
    cut_sym_uniform_E2_small D R h hfix hsc hd ?_⟩
  all_goals
    intro η hη
    obtain ⟨C,hC,HC⟩ := hb η hη
    refine ⟨C,hC,?_⟩
    filter_upwards [HC] with N hn z hz s hs
    obtain ⟨hg,hH,hB,_,hM,hP,hD,hW⟩ := hn z hz s hs
  · refine ⟨hD,fun i x => ?_⟩
    have he (j : Phase) : ‖rieszKernel 2 (x-position j)‖ = ‖rieszKernel 2 (position j-x)‖ := by
      rw [show x-position j = -(position j-x) by abel,rieszKernel_neg,norm_neg]
    simp_rw [he]
    exact hW i x
  · exact ⟨hg,hH,hB,hM,hP⟩
  · exact hD

end RieszChaos.ProofsB
