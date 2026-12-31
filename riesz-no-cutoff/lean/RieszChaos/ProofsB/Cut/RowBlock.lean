module

public import RieszChaos.ProofsB.Cut.TreeBlockData
public import RieszChaos.ProofsB.Cut.TrialTransfer

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Function

variable {N : ℕ}

noncomputable def cut_row_block (D : CutTrial) (a : CutTreeBlock N) : SignBlock N :=
  match he : a.k with
  | none => .pair a.i a.j a.pred_ne
  | some k => .triple a.i a.j k a.pred_ne (a.visit_ne k he).1.symm
      (a.visit_ne k he).2.symm (switchC D.χ D.row N)

noncomputable def cut_row_coeff (D : CutTrial) (a : CutTreeBlock N) (Z : Config N) : ℝ :=
  a.k.elim 1 fun k => switchC D.χ D.row N (Z a.i) (Z k)

theorem cut_row_value (D : CutTrial) (n : ℕ) (a : CutTreeBlock N) (s t : ℝ) (Z : Config N) :
    cut_block_value D n (cut_row_block D a) s t Z =
      cut_raw D n N s a.i a.j t Z * cut_row_coeff D a Z := by
  cases a with
  | mk i j k h h' =>
    cases k <;> simp [cut_block_value,cut_row_block,cut_row_coeff,mul_comm]

theorem cut_row_indices (D : CutTrial) (a : CutTreeBlock N) :
    (cut_row_block D a).indices = cut_tree_block_marks a ∧
      (cut_row_block D a).isTriple = a.k.isSome := by
  cases a with
  | mk i j k h h' => cases k <;> exact ⟨rfl,rfl⟩

theorem cut_row_meas (D : CutTrial) (hn : 1 ≤ N) :
    Measurable (uncurry (switchC D.χ D.row N)) := by
  have hm := (continuous_const (y := (1/4:ℝ))).mul (continuous_switchMinimum D.row hn)
  exact (D.hχ.contDiffOn.continuousOn.comp_continuous hm fun p =>
    mul_nonneg (by norm_num) (switchMinimum_nonneg _ _ _ _)).measurable

theorem cut_row_valid (D : CutTrial) (hn : 1 ≤ N) (a : CutTreeBlock N) :
    (cut_row_block D a).valid ∧ Measurable (cut_row_coeff D a) := by
  cases a with
  | mk i j k h h' =>
    cases k with
    | none => exact ⟨trivial,measurable_const⟩
    | some k =>
      have hm := (cut_row_meas D hn).comp (show Measurable (fun Z : Config N => (Z i,Z k)) from
        (measurable_pi_apply i).prodMk (measurable_pi_apply k))
      exact ⟨cut_row_meas D hn,hm⟩

theorem cut_row_unit (D : CutTrial) (a : CutTreeBlock N) (z w : Phase) :
    |(cut_row_block D a).multiplier z w| ≤
      if (cut_row_block D a).isTriple then switchS D.row N z w else 1 := by
  cases a with
  | mk i j k h h' =>
    cases k with
    | none => simp [cut_row_block,SignBlock.multiplier,SignBlock.isTriple]
    | some k => exact abs_switchC_le_switchS D.hχ _ _ _ _

theorem cut_row_dom (D : CutTrial) (a : CutTreeBlock N) (Z : Config N) :
    |cut_row_coeff D a Z| ≤ a.k.elim 1 (fun k => switchS D.row N (Z a.i) (Z k)) ∧
    |cut_row_coeff D a Z| ≤ 1 := by
  unfold cut_row_coeff
  cases a.k with
  | none => simp
  | some k =>
    have h := abs_switchC_le_switchS D.hχ D.row N (Z a.i) (Z k)
    exact ⟨h,h.trans (by unfold switchS; split <;> norm_num)⟩

end RieszChaos.ProofsB
