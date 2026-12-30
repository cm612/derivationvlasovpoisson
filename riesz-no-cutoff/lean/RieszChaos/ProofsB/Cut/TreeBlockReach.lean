module

public import RieszChaos.ProofsB.Cut.TreeBlockGraph

@[expose] public section
namespace RieszChaos.ProofsB

open SimpleGraph

/-- The component relation on block occurrences agrees with the
component relation on their sampled labels in the interaction graph. -/
theorem cut_tree_block_reach {N : ℕ} {ι : Type*}
    (B : ι → Finset (Fin N)) (G : SimpleGraph (Fin N))
    (hB : ∀ a i j, i ∈ B a → j ∈ B a → G.Reachable i j)
    (hG : ∀ i j, G.Adj i j → ∃ a, i ∈ B a ∧ j ∈ B a)
    {a b : ι} {i j : Fin N} (hi : i ∈ B a) (hj : j ∈ B b) :
    (cut_tree_block_graph B).Reachable a b ↔ G.Reachable i j := by
  have hpair (x y : ι) {k : Fin N} (hx : k ∈ B x) (hy : k ∈ B y) :
      (cut_tree_block_graph B).Reachable x y := by
    by_cases he : x = y
    · subst y
      rfl
    · exact (show (cut_tree_block_graph B).Adj x y from
        ⟨he,Finset.not_disjoint_iff.mpr ⟨k,hx,hy⟩⟩).reachable
  constructor
  · rintro ⟨p⟩
    induction p generalizing i j with
    | nil => exact hB _ _ _ hi hj
    | cons he _ ih =>
      obtain ⟨k,hkx,hky⟩ := Finset.not_disjoint_iff.mp he.2
      exact (hB _ _ _ hi hkx).trans (ih hky hj)
  · rintro ⟨p⟩
    induction p generalizing a b with
    | nil => exact hpair _ _ hi hj
    | cons he _ ih =>
      obtain ⟨c,hc,hc'⟩ := hG _ _ he
      exact (hpair _ _ hi hc).trans (ih hc' hj)

end RieszChaos.ProofsB
