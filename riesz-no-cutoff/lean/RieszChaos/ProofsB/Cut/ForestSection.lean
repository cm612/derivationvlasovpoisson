module

public import RieszChaos.Setting.Measures

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory

/-- Each moving label corresponds to one edge, with its parent strictly
closer to a frozen root. The depth cap is independent of N. -/
structure CutForest {N : ℕ} (ι : Type) (m : ℕ) where
  child : ι → Fin N
  parent : Fin N → Fin N
  depth : Fin N → ℕ
  bound : ∀ k, depth k ≤ m
  lower : ∀ k, 0 < depth k → depth (parent k) < depth k
  active : ∀ a, 0 < depth (child a)
  cover : ∀ k, 0 < depth k → ∃ a, child a = k
  injective : Function.Injective child

variable {N m : ℕ} {ι : Type} (T : CutForest (N := N) ι m)

open Classical in
noncomputable def cut_forest_replace (Z : Config N) (p : ι → Phase) (k : Fin N) : Phase :=
  if h : ∃ a, T.child a = k then p h.choose else Z k

theorem cut_forest_replace_child (Z : Config N) (p : ι → Phase) (a : ι) :
    cut_forest_replace T Z p (T.child a) = p a := by
  have h : ∃ i, T.child i = T.child a := ⟨_,rfl⟩
  unfold cut_forest_replace
  rw [dite_eq_left h,T.injective h.choose_spec]

theorem cut_forest_replace_root (Z : Config N) (p : ι → Phase)
    (k : Fin N) (hk : T.depth k = 0) :
    cut_forest_replace T Z p k = Z k := by
  have h : ¬ ∃ a, T.child a = k := by
    rintro ⟨a,rfl⟩
    exact (T.active a).ne hk.symm
  exact dite_eq_right h

theorem cut_forest_replace_meas :
    Measurable (fun p : Config N × (ι → Phase) => cut_forest_replace T p.1 p.2) := by
  refine Measurable.of_eval fun k => ?_
  rcases Nat.eq_zero_or_pos (T.depth k) with hk|hk
  · simp only [cut_forest_replace_root T _ _ k hk]
    exact (measurable_pi_apply k).comp measurable_fst
  obtain ⟨a,rfl⟩ := T.cover k hk
  simp only [cut_forest_replace_child]
  exact (measurable_pi_apply a).comp measurable_snd

noncomputable def cut_forest_section (Z : Config N) (v x : ι → Pos) : Config N :=
  cut_forest_replace T Z (fun a => (x a,v a))

theorem cut_forest_section_meas (Z : Config N) (v : ι → Pos) :
    Measurable (cut_forest_section T Z v) :=
  (cut_forest_replace_meas T).comp (measurable_const.prodMk
    (Measurable.of_eval fun a => (measurable_pi_apply a).prodMk measurable_const))

theorem cut_forest_section_velocity (Z : Config N) (v x y : ι → Pos) (k : Fin N) :
    velocity (cut_forest_section T Z v x k) = velocity (cut_forest_section T Z v y k) := by
  rcases Nat.eq_zero_or_pos (T.depth k) with hk|hk
  · simp [cut_forest_section,cut_forest_replace_root T _ _ k hk]
  obtain ⟨a,rfl⟩ := T.cover k hk
  simp [cut_forest_section,cut_forest_replace_child,velocity]

end RieszChaos.ProofsB
