module

public import RieszChaos.ProofsB.SignCore.Sgt1
public import RieszChaos.ProofsB.Cut.ForestSection

/-! # A cut forest on a finite acyclic set of edges

Every acyclic set `F` of non-loop edges on `Fin N` is the edge set of a `CutForest`, with
one moving label for each edge (the child) and its parent. -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

open scoped Classical in
/-- One root per connected component: the least vertex joined to `v`. -/
theorem sgmc3_root_exists {N : ℕ} (F : Finset (Sym2 (Fin N))) (v : Fin N) :
    (Finset.univ.filter fun w : Fin N => (SimpleGraph.fromEdgeSet (F : Set (Sym2 (Fin N)))).Reachable v w).Nonempty :=
  ⟨v, by simp⟩

open scoped Classical in
/-- The root map, chosen as the least vertex of the component. -/
noncomputable def sgmc3_rho {N : ℕ} (F : Finset (Sym2 (Fin N))) (v : Fin N) : Fin N :=
  (Finset.univ.filter fun w : Fin N =>
    (SimpleGraph.fromEdgeSet (F : Set (Sym2 (Fin N)))).Reachable v w).min' (sgmc3_root_exists F v)

theorem sgmc3_rho_reach {N : ℕ} (F : Finset (Sym2 (Fin N))) (v : Fin N) :
    SgwJoin F v (sgmc3_rho F v) := by
  classical
  unfold sgmc3_rho
  have hm := Finset.min'_mem (Finset.univ.filter fun w : Fin N =>
    (SimpleGraph.fromEdgeSet (F : Set (Sym2 (Fin N)))).Reachable v w) (sgmc3_root_exists F v)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
  exact hm

theorem sgmc3_rho_eq {N : ℕ} (F : Finset (Sym2 (Fin N))) (v w : Fin N) (h : SgwJoin F v w) :
    sgmc3_rho F v = sgmc3_rho F w := by
  classical
  have hG := h
  unfold SgwJoin at hG
  apply le_antisymm
  · unfold sgmc3_rho
    apply Finset.min'_le
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hG.trans (sgmc3_rho_reach F w)
  · unfold sgmc3_rho
    apply Finset.min'_le
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hG.symm.trans (sgmc3_rho_reach F v)

/-- A cut forest whose edges are exactly the edges of an acyclic set `F`, with depth at most
the number of edges. Every edge of `F` is the edge `(child, parent child)` of exactly one
moving label. -/
theorem sgmc3_forest_of_edges {N : ℕ} (F : Finset (Sym2 (Fin N))) (hd : ∀ e ∈ F, ¬ e.IsDiag)
    (ha : (SimpleGraph.fromEdgeSet (F : Set (Sym2 (Fin N)))).IsAcyclic) (m : ℕ) (hm : F.card ≤ m) :
    ∃ (ι : Type) (_ : Fintype ι) (G : CutForest (N := N) ι m),
      (∀ a, s(G.child a, G.parent (G.child a)) ∈ F) ∧
      (∀ e ∈ F, ∃ a, s(G.child a, G.parent (G.child a)) = e) ∧
      (∀ a b, s(G.child a, G.parent (G.child a)) = s(G.child b, G.parent (G.child b)) → a = b) := by
  classical
  obtain ⟨parent, depth, h0, hlow, hcov, huniq, hbound⟩ :=
    sgt_root F hd ha (sgmc3_rho F) (sgmc3_rho_reach F) (fun v w h => sgmc3_rho_eq F v w h)
  refine ⟨{v : Fin N // 0 < depth v}, inferInstance, ?_, ?_, ?_, ?_⟩
  · exact
    { child := fun a => a.1
      parent := parent
      depth := depth
      bound := fun k => le_trans (hbound k) hm
      lower := fun k hk => (hlow k hk).2
      active := fun a => a.2
      cover := fun k hk => ⟨⟨k, hk⟩, rfl⟩
      injective := fun a b h => Subtype.ext h }
  · intro a
    exact (hlow a.1 a.2).1
  · intro e he
    obtain ⟨v, hv, hve⟩ := hcov e he
    exact ⟨⟨v, hv⟩, hve⟩
  · intro a b hab
    exact Subtype.ext (huniq a.1 b.1 a.2 b.2 hab)

end RieszChaos.ProofsB
