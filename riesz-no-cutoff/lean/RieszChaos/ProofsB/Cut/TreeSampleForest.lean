module

public import RieszChaos.ProofsB.Cut.TreeGraphComponents
public import RieszChaos.ProofsB.Cut.TreeSelectChartCount
public import RieszChaos.ProofsB.Cut.TreeChartEdges

@[expose] public section
namespace RieszChaos.ProofsB

open SimpleGraph
open scoped Sym2

/-- Actual undirected interactions of a sampled block. -/
def cut_tree_pred_pair {N : ℕ} (A : CutTreeBlock N) : Sym2 (Fin N) := s(A.i,A.j)

def cut_tree_visit_pair {N : ℕ} (A : CutTreeBlock N) (k : Fin N) : Sym2 (Fin N) := s(A.i,k)

/-- Realize a seed-preserving spanning forest as chart coordinates,
with the exact number of roots and a source occurrence for each edge. -/
theorem cut_tree_sample_forest {N : ℕ} {ι : Type} [Fintype ι]
    (A : ι → CutTreeBlock N) [Fintype (cut_tree_active_marks A)]
    (hA : ∀ a, ∃ b, a ≠ b ∧
      (cut_tree_block_graph (fun a => cut_tree_block_marks (A a))).Reachable a b) :
    let V := cut_tree_active_marks A
    let K := cut_tree_block_graph (fun a => cut_tree_block_marks (A a))
    ∃ a b : K.ConnectedComponent → ι,
      (∀ c, K.connectedComponentMk (a c) = c ∧ K.connectedComponentMk (b c) = c ∧ a c ≠ b c ∧
        (cut_tree_prediction_edge A (a c) ≠ cut_tree_prediction_edge A (b c) ∨
          ∀ x, K.connectedComponentMk x = c →
            cut_tree_prediction_edge A x = cut_tree_prediction_edge A (a c))) ∧
      ∃ (κ : Type) (_ : Fintype κ) (F : CutForest (N := N) κ (Fintype.card V)),
        Nat.card κ + Nat.card K.ConnectedComponent = Fintype.card V ∧
        (∀ c,
          (∃ t, cut_tree_chart_edges F t = cut_tree_pred_pair (A (a c))) ∧
          (∃ t, cut_tree_chart_edges F t = cut_tree_pred_pair (A (b c)))) ∧
        ∀ t, (∃ u, cut_tree_chart_edges F t = cut_tree_pred_pair (A u)) ∨
          ∃ u k, (A u).k = some k ∧ cut_tree_chart_edges F t = cut_tree_visit_pair (A u) k := by
  classical
  intro V K
  obtain ⟨a,b,hseed,T,hTG,hT,hreach,hedges⟩ := cut_tree_actual_selection A hA
  let emb : V ↪ Fin N := ⟨Subtype.val,Subtype.val_injective⟩
  obtain ⟨T',h₁,h₂,_,_,κ,_,F,hcount,hchild,hedge⟩ :=
    cut_tree_select_chart_count emb T T le_rfl hT
  have hTT : T' = T := le_antisymm h₂ h₁
  subst T'
  have hcard : Nat.card T.ConnectedComponent = Nat.card K.ConnectedComponent := by
    let G := cut_tree_active_graph A
    have hrel : ∀ x y : V, T.Reachable x y ↔ G.Reachable x y :=
      fun x y => by rw [hreach]
    have H : T.ConnectedComponent ≃ G.ConnectedComponent :=
      Quot.congrRight (fun x y => hrel x y)
    exact (Nat.card_congr H).trans (Nat.card_congr (cut_tree_graph_components A).symm)
  refine ⟨a,b,hseed,κ,inferInstance,F,by rwa [hcard] at hcount,?_⟩
  have hretain (u : ι) (hu : T.Adj (cut_tree_pred_end A u false) (cut_tree_pred_end A u true)) :
      ∃ t, cut_tree_chart_edges F t = cut_tree_pred_pair (A u) := by
    rcases (hedge _ _).1 hu with ⟨t,hx,hy⟩|⟨t,hx,hy⟩
    · exact ⟨t,Sym2.eq_iff.mpr (Or.inl ⟨hx,hy⟩)⟩
    · exact ⟨t,Sym2.eq_iff.mpr (Or.inr ⟨hx,hy⟩)⟩
  refine ⟨fun c => ⟨hretain _ (hedges c).1,hretain _ (hedges c).2⟩,?_⟩
  intro t
  obtain ⟨x,z,hx,hz⟩ := hchild t
  have hadj : T.Adj x z := (hedge x z).2 (Or.inl ⟨t,hx,hz⟩)
  have hout : (cut_tree_mark_graph A).Adj x.val z.val := hTG hadj
  have hraw := ((SimpleGraph.fromRel_adj
    (fun x y => ∃ a, (A a).i = x ∧ ((A a).j = y ∨ (A a).k = some y))
    x.val z.val).1 hout).2
  rcases hraw with ⟨u,hi,hj⟩|⟨u,hi,hj⟩
  · rcases hj with hj|hj
    · exact Or.inl ⟨u,Sym2.eq_iff.mpr (Or.inl ⟨hx.trans hi.symm,hz.trans hj.symm⟩)⟩
    · exact Or.inr ⟨u,z.val,hj,Sym2.eq_iff.mpr (Or.inl ⟨hx.trans hi.symm,hz⟩)⟩
  · rcases hj with hj|hj
    · exact Or.inl ⟨u,Sym2.eq_iff.mpr (Or.inr ⟨hx.trans hj.symm,hz.trans hi.symm⟩)⟩
    · exact Or.inr ⟨u,x.val,hj,Sym2.eq_iff.mpr (Or.inr ⟨hx,hz.trans hi.symm⟩)⟩

end RieszChaos.ProofsB
