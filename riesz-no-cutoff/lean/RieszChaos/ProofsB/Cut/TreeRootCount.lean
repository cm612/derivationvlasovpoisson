module

public import RieszChaos.ProofsB.Cut.TreeSelect
public import Mathlib.Data.Fintype.Card

@[expose] public section
namespace RieszChaos.ProofsB

open SimpleGraph

/-- The chosen roots contribute exactly one label per component.
The remaining sampled labels are the moving coordinates. -/
theorem cut_tree_root_count {V : Type*} [Fintype V]
    (G : SimpleGraph V) (root : V → V)
    (hr : ∀ x, G.Reachable x (root x))
    (hc : ∀ x y, G.Reachable x y → root x = root y)
    (d : V → ℕ) (hd : ∀ x, d x = 0 ↔ x = root x) :
    Nat.card {x : V // 0 < d x} + Nat.card G.ConnectedComponent = Fintype.card V := by
  classical
  let Z := {x : V // ¬ 0 < d x}
  let f : Z → G.ConnectedComponent := fun x => G.connectedComponentMk x.val
  have hz (x : Z) : x.val = root x.val := (hd _).1 (Nat.eq_zero_of_not_pos x.property)
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      have hh := SimpleGraph.ConnectedComponent.exact h
      exact Subtype.ext ((hz x).trans ((hc _ _ hh).trans (hz y).symm))
    · intro c
      induction c using SimpleGraph.ConnectedComponent.ind with
      | _ x =>
        have h := hc _ _ (hr x)
        refine ⟨⟨root x,fun hpos => (Nat.ne_of_gt hpos) ((hd _).2 h)⟩,?_⟩
        exact SimpleGraph.ConnectedComponent.sound (hr x).symm
  have he := Nat.card_congr (Equiv.ofBijective f hf)
  rw [← he, Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  have H := Fintype.card_subtype_compl (fun x : V => 0 < d x)
  change Fintype.card Z = Fintype.card V - Fintype.card { x : V // 0 < d x } at H
  have Hle : Fintype.card {x : V // 0 < d x} ≤ Fintype.card V :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  omega

end RieszChaos.ProofsB
