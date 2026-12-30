module

public import RieszChaos.ProofsB.Cut.TreeRootCount
public import RieszChaos.ProofsB.Cut.ForestSection

@[expose] public section
namespace RieszChaos.ProofsB
open SimpleGraph

/-- An acyclic seed extends to a chart forest on the actual labels.
Only sampled marks can be chart variables. -/
theorem cut_tree_select_chart_count {V : Type} [Fintype V] {N : ℕ} (e : V ↪ Fin N)
    (G H : SimpleGraph V) (hle : H ≤ G) (hH : H.IsAcyclic) :
    ∃ (T : SimpleGraph V), H ≤ T ∧ T ≤ G ∧ T.IsAcyclic ∧ T.Reachable = G.Reachable ∧
      ∃ (ι : Type) (_ : Fintype ι) (F : CutForest (N := N) ι (Fintype.card V)),
        Nat.card ι + Nat.card T.ConnectedComponent = Fintype.card V ∧
        (∀ a, ∃ x y, F.child a = e x ∧ F.parent (F.child a) = e y) ∧
        ∀ x y, T.Adj x y ↔
          (∃ a, F.child a = e x ∧ F.parent (F.child a) = e y) ∨
          (∃ a, F.child a = e y ∧ F.parent (F.child a) = e x) := by
  classical
  obtain ⟨T,hHT,hTG,hT,hreach⟩ := cut_tree_select_seed G H hle hH
  have hr (c : T.ConnectedComponent) : ∃ x, T.connectedComponentMk x = c :=
    c.ind fun x => ⟨x,rfl⟩
  let root := fun x : V => (hr (T.connectedComponentMk x)).choose
  have hroot (x : V) : T.Reachable x (root x) :=
    SimpleGraph.ConnectedComponent.exact ((hr (T.connectedComponentMk x)).choose_spec).symm
  have hrc (x y : V) (h : T.Reachable x y) : root x = root y := by
    unfold root
    rw [SimpleGraph.ConnectedComponent.sound h]
  obtain ⟨p,d,hb,hd0,hl,ha⟩ := cut_tree_select_orient T hT root hroot hrc
  let range := fun k : Fin N => ∃ x, e x = k
  let depth := fun k => if h : range k then d h.choose else 0
  let parent := fun k => if h : range k then e (p h.choose) else k
  have hs (x : V) : range (e x) := ⟨x,rfl⟩
  have hv (x : V) : (hs x).choose = x := e.injective (hs x).choose_spec
  have hd (x : V) : depth (e x) = d x := by simp only [depth,dite_eq_left (hs x),hv]
  have hp (x : V) : parent (e x) = e (p x) := by simp only [parent,dite_eq_left (hs x),hv]
  have hactive (k : Fin N) (hk : 0 < depth k) : ∃ x, e x = k := by
    by_contra h
    simp [depth,h,range] at hk
  let ι := {x : V // 0 < d x}
  let F : CutForest (N := N) ι (Fintype.card V) :=
    { child := fun x => e x.val
      parent := parent
      depth := depth
      bound := fun k => by
        by_cases h : range k
        · obtain ⟨x,rfl⟩ := h
          rw [hd]; exact hb x
        · simp [depth,h]
      lower := fun k hk => by
        obtain ⟨x,rfl⟩ := hactive k hk
        rw [hd] at hk
        rw [hp,hd,hd]
        exact hl x hk
      active := fun a => by rw [hd]; exact a.property
      cover := fun k hk => by
        obtain ⟨x,rfl⟩ := hactive k hk
        rw [hd] at hk
        exact ⟨⟨x,hk⟩,rfl⟩
      injective := fun _ _ h => Subtype.ext (e.injective h) }
  have hcount : Nat.card ι + Nat.card T.ConnectedComponent = Fintype.card V :=
    cut_tree_root_count T root hroot hrc d hd0
  refine ⟨T,hHT,hTG,hT,hreach,ι,inferInstance,F,hcount,fun a => ⟨a.val,p a.val,rfl,hp a.val⟩,?_⟩
  have hstep (x y : V) : (∃ a, F.child a = e x ∧ F.parent (F.child a) = e y) ↔
      0 < d x ∧ p x = y := by
    constructor
    · rintro ⟨a,h₁,h₂⟩
      have hax : a.val = x := e.injective h₁
      change parent (e a.val) = e y at h₂
      rw [hp,hax] at h₂
      exact ⟨hax ▸ a.property,e.injective h₂⟩
    · rintro ⟨hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl,hp x⟩
  intro x y
  rw [hstep,hstep]
  exact ha x y

end RieszChaos.ProofsB
