module

public import RieszChaos.ProofsB.Cut.TreeAllocation

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter

/-- Reindex the selected edges, and enlarge the depth bound if needed. -/
def cut_tree_remap {N m m' : ℕ} {ι κ : Type} (T : CutForest (N := N) ι m)
    (e : κ ≃ ι) (hm : m ≤ m') : CutForest (N := N) κ m' where
  child := T.child ∘ e
  parent := T.parent
  depth := T.depth
  bound k := (T.bound k).trans hm
  lower := T.lower
  active a := T.active (e a)
  cover k hk := by
    obtain ⟨a,ha⟩ := T.cover k hk
    exact ⟨e.symm a,by simp [ha]⟩
  injective := T.injective.comp e.injective

theorem cut_tree_remap_edge {N m m' : ℕ} {ι κ : Type} (T : CutForest (N := N) ι m)
    (e : κ ≃ ι) (hm : m ≤ m') (a : κ) :
    cut_tree_chart_edges (cut_tree_remap T e hm) a = cut_tree_chart_edges T (e a) := rfl

/-- Partition a chart into reserved edges, remaining predictions, and
visits according to the assigned factor. -/
theorem cut_tree_remap_types {κ S O V : Type} [Fintype κ] [Fintype S]
    (rep : S ↪ κ) (f : κ ↪ O ⊕ V)
    (hrep : ∀ s, ∃ o, f (rep s) = Sum.inl o) :
    ∃ (P W : Type) (_ : Fintype P) (_ : Fintype W) (e : (P ⊕ (S ⊕ W)) ≃ κ),
      (∀ s, e (.inr (.inl s)) = rep s) ∧
      (∀ p, ∃ o, f (e (.inl p)) = Sum.inl o) ∧
      (∀ w, ∃ v, f (e (.inr (.inr w))) = Sum.inr v) := by
  classical
  let R := Set.range rep
  let Pred := {k : κ | ∃ o, f k = Sum.inl o}
  have hsub : R ⊆ Pred := by rintro _ ⟨s,rfl⟩; exact hrep s
  let P := Pred ∩ Rᶜ
  let W := Predᶜ
  let f' : P ⊕ (S ⊕ W) → κ := Sum.elim Subtype.val (Sum.elim rep Subtype.val)
  have hin : Function.Injective f' := by
    intro x y h
    rcases x with a|(b|c) <;> rcases y with a'|(b'|c')
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact False.elim (a.property.2 ⟨b',h.symm⟩)
    · change a.val = c'.val at h
      exact False.elim (c'.property (h ▸ a.property.1))
    · exact False.elim (a'.property.2 ⟨b,h⟩)
    · exact congrArg (fun s => Sum.inr (Sum.inl s)) (rep.injective h)
    · change rep b = c'.val at h
      exact False.elim (c'.property (h ▸ hsub ⟨b,rfl⟩))
    · change c.val = a'.val at h
      exact False.elim (c.property (h.symm ▸ a'.property.1))
    · change c.val = rep b' at h
      exact False.elim (c.property (h.symm ▸ hsub ⟨b',rfl⟩))
    · exact congrArg (fun w => Sum.inr (Sum.inr w)) (Subtype.ext h)
  have hsu : Function.Surjective f' := by
    intro k
    by_cases hk : k ∈ Pred
    · by_cases hR : k ∈ R
      · obtain ⟨s,rfl⟩ := hR
        exact ⟨.inr (.inl s),rfl⟩
      · exact ⟨.inl ⟨k,hk,hR⟩,rfl⟩
    · exact ⟨.inr (.inr ⟨k,hk⟩),rfl⟩
  let e := Equiv.ofBijective f' ⟨hin,hsu⟩
  refine ⟨P,W,inferInstance,inferInstance,e,fun _ => rfl,fun p => p.property.1,?_⟩
  intro w
  cases h : f w.val with
  | inl o => exact (w.property ⟨o,h⟩).elim
  | inr v => exact ⟨v,h⟩

end RieszChaos.ProofsB
