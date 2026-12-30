module

public import Mathlib.Logic.Equiv.Set
public import Mathlib.Data.Fintype.Card

@[expose] public section
namespace RieszChaos.ProofsB

open Set

/-- Extend the designated retained occurrences and repeated pairs to an
exact partition by adding the unused occurrences. -/
theorem cut_tree_occurrence_partition {P S Ω : Type} [Fintype Ω]
    (ret : P ↪ Ω) (rep : (S × Bool) ↪ Ω)
    (hd : Disjoint (Set.range ret) (Set.range rep)) :
    ∃ (E : Type) (_ : Fintype E) (e : (P ⊕ ((S × Bool) ⊕ E)) ≃ Ω),
      (∀ p, e (.inl p) = ret p) ∧
      (∀ a b, e (.inr (.inl (a,b))) = rep (a,b)) := by
  classical
  let f : P ⊕ (S × Bool) → Ω := Sum.elim ret rep
  have hf : Function.Injective f := by
    intro x y he
    rcases x with x|x <;> rcases y with y|y
    · exact congrArg Sum.inl (ret.injective he)
    · have H : ret x ∈ Set.range ret ∩ Set.range rep := ⟨⟨x,rfl⟩,⟨y,he.symm⟩⟩
      exact False.elim (Set.disjoint_left.mp hd H.1 H.2)
    · have H : ret y ∈ Set.range ret ∩ Set.range rep := ⟨⟨y,rfl⟩,⟨x,he⟩⟩
      exact False.elim (Set.disjoint_left.mp hd H.1 H.2)
    · exact congrArg Sum.inr (rep.injective he)
  let E := ((Set.range f)ᶜ : Set Ω)
  let e₁ := Equiv.ofInjective f hf
  let e₂ := Equiv.Set.sumCompl (Set.range f)
  let e := (Equiv.sumAssoc P (S × Bool) E).symm.trans
    ((Equiv.sumCongr e₁ (Equiv.refl E)).trans e₂)
  exact ⟨E,inferInstance,e,fun _ => rfl,fun _ _ => rfl⟩

end RieszChaos.ProofsB
