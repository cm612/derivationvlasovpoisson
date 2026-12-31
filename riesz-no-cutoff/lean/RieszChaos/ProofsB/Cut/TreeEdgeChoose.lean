module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Embedding.Basic

@[expose] public section
namespace RieszChaos.ProofsB

/-- Each selected forest edge is assigned a genuine block factor. A
prediction takes precedence, and a prescribed seed occurrence is kept. -/
theorem cut_tree_edge_choose {ι E P W : Type*} (edge : ι ↪ E)
    (pred : P → E) (visit : W → E) (seed : ι → Option P)
    (hseed : ∀ i p, seed i = some p → pred p = edge i)
    (h : ∀ i, (∃ p, pred p = edge i) ∨ ∃ w, visit w = edge i) :
    ∃ f : ι ↪ (P ⊕ W),
      (∀ i, Sum.elim pred visit (f i) = edge i) ∧
      (∀ i p, seed i = some p → f i = Sum.inl p) ∧
      (∀ i, (∃ p, pred p = edge i) → ∃ p, f i = Sum.inl p) := by
  classical
  let pickPred := fun i => ∃ p, pred p = edge i
  have hp (i) (hi : ¬pickPred i) : ∃ w, visit w = edge i :=
    (h i).resolve_left hi
  let f := fun i => match seed i with
    | some p => Sum.inl p
    | none => if hi : pickPred i then Sum.inl hi.choose else Sum.inr (hp i hi).choose
  have hf (i) : Sum.elim pred visit (f i) = edge i := by
    unfold f
    cases hs : seed i with
    | some p => exact hseed i p hs
    | none =>
      by_cases hi : pickPred i
      · simpa only [hs,dite_eq_left hi,Sum.elim_inl] using hi.choose_spec
      · simpa only [hs,dite_eq_right hi,Sum.elim_inr] using (hp i hi).choose_spec
  refine ⟨⟨f,fun i j hij => edge.injective ((hf i).symm.trans
    ((congrArg (Sum.elim pred visit) hij).trans (hf j)))⟩,hf,?_⟩
  refine ⟨fun i p hi => by change f i = _; simp [f,hi],?_⟩
  intro i hi
  cases he : seed i with
  | some p => exact ⟨p,by change f i = _; simp [f,he]⟩
  | none => exact ⟨hi.choose,by change f i = _; simp [f,he,pickPred,hi]⟩

end RieszChaos.ProofsB
