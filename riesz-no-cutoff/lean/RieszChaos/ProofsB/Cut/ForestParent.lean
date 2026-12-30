module

public import RieszChaos.ProofsB.Cut.ForestSection

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Function

variable {N m : ℕ} {ι : Type} (T : CutForest (N := N) ι m)

noncomputable def cut_forest_v (Z : Config N) (v : ι → Pos) (k : Fin N) : Pos :=
  velocity (cut_forest_section T Z v 0 k)

theorem cut_forest_v_child (Z : Config N) (v : ι → Pos) (a : ι) :
    cut_forest_v T Z v (T.child a) = v a := by
  simp [cut_forest_v,cut_forest_section,cut_forest_replace_child,velocity]

theorem cut_forest_v_meas (Z : Config N) (k : Fin N) :
    Measurable (fun v => cut_forest_v T Z v k) := by
  rcases Nat.eq_zero_or_pos (T.depth k) with hk|hk
  · simp only [cut_forest_v,cut_forest_section,cut_forest_replace_root T _ _ k hk]
    exact measurable_const
  obtain ⟨a,rfl⟩ := T.cover k hk
  simp only [cut_forest_v_child]
  exact measurable_pi_apply _

theorem cut_forest_v_update [DecidableEq ι] (Z : Config N) (v : ι → Pos)
    (a b : ι) (h : T.depth (T.child b) ≤ T.depth (T.child a)) (u : Pos) :
    cut_forest_v T Z (update v a u) (T.parent (T.child b)) =
      cut_forest_v T Z v (T.parent (T.child b)) := by
  let k := T.parent (T.child b)
  have hk : T.depth k < T.depth (T.child a) := (T.lower _ (T.active b)).trans_le h
  change cut_forest_v T Z (update v a u) k = cut_forest_v T Z v k
  rcases Nat.eq_zero_or_pos (T.depth k) with hz|hz
  · simp only [cut_forest_v,cut_forest_section,cut_forest_replace_root T _ _ k hz]
  obtain ⟨c,hc⟩ := T.cover k hz
  have hca : c ≠ a := by
    rintro rfl
    exact hk.ne (congrArg T.depth hc.symm)
  rw [← hc,cut_forest_v_child,cut_forest_v_child,update_of_ne hca]

end RieszChaos.ProofsB
