module

public import RieszChaos.ProofsB.Cut.TreeShellIntegrated
public import RieszChaos.ProofsB.Cut.TrpRepeated

@[expose] public section
namespace RieszChaos.ProofsB

open scoped Sym2 ENNReal

/-- Shell selection and absolute impulses are insensitive to the
orientation chosen by the forest. -/
theorem cut_tree_shell_raw_symm (D : CutTrial) (n N : ℕ) (s : ℝ) (i j : Fin N)
    (r u : ℝ) (Z : Config N) :
    cut_tree_shell_raw D n N s i j r u Z = cut_tree_shell_raw D n N s j i r u Z := by
  have he : ‖cut_tree_position D n N s i j u Z‖ = ‖cut_tree_position D n N s j i u Z‖ := by
    unfold cut_tree_position
    rw [cut_triple_predicted_symm D n N s i j i,
      cut_triple_predicted_symm D n N s i j j,norm_sub_rev]
  simp only [cut_tree_shell_raw,he,cut_triple_raw_symm D n N s i j u Z]

theorem cut_tree_integrated_factor_eq (D : CutTrial) (n N : ℕ) (s : ℝ)
    (i j k l : Fin N) (h : s(i,j) = s(k,l))
    (p : Bool) (r : Option ℝ) (Z : Config N) :
    cut_tree_integrated_factor D n N s i j p r Z =
      cut_tree_integrated_factor D n N s k l p r Z := by
  rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · cases p <;> cases r
    · exact congrArg ENNReal.ofReal (cut_triple_switch_symm _ _ _ _)
    · exact congrArg ENNReal.ofReal (cut_triple_switch_symm _ _ _ _)
    · simp [cut_tree_integrated_factor,cut_triple_raw_symm D n N s i j]
    · simp [cut_tree_integrated_factor,cut_tree_shell_raw_symm D n N s i j]

end RieszChaos.ProofsB
