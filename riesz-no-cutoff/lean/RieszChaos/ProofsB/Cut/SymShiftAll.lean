module
public import RieszChaos.ProofsB.Cut.SymN5Closed
public import RieszChaos.ProofsB.Cut.SymN4Canonical
public import RieszChaos.ProofsB.Cut.SymForceRows
public import RieszChaos.ProofsB.Cut.SymComplementCanonical

@[expose] public section
namespace RieszChaos.ProofsB

theorem cut_sym_shift_all (D : CutTrial) (R : ℕ → ℝ) (h : cut_sym_data D R) :
    ∀ m, cut_sym_shift_part D R m := by
  let q := shellMidScaleDataCoulomb
  have hd : ∀ z∈cut_coul_midpoint_window, (expScalesCoulomb z).d ≤ 2-2 := by
    intro z _
    change (0:ℝ) ≤ 2-2
    norm_num
  have hfix := cut_sym_fixed_all D R h
  obtain ⟨h₃,h₆,h₈,h₉⟩ := cut_sym_force_rows D R h hfix
    (cut_sym_M3_base_of_moments q D R h hd) (cut_sym_M3_marked_of_moments q D R h hd)
  have h₄ := cut_sym_complement_part_all D R h
  intro m
  fin_cases m
  · exact cut_sym_N5_drift_closed D R h hfix
  · exact cut_sym_N5_spatial_closed D R h hfix
  · exact cut_sym_E2_U_all D R h
  · exact h₃
  · exact h₄ false
  · exact h₄ true
  · exact h₆ false
  · exact h₆ true
  · exact h₈
  · exact h₉ false
  · exact h₉ true

end RieszChaos.ProofsB
