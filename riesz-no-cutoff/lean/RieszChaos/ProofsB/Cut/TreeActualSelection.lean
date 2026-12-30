module

public import RieszChaos.ProofsB.Cut.TreeActiveGraph
public import RieszChaos.ProofsB.Cut.TreeComponentSeeds
public import RieszChaos.ProofsB.Cut.TreeSeedUnion
public import RieszChaos.ProofsB.Cut.TreeSelectChart

@[expose] public section
namespace RieszChaos.ProofsB

open SimpleGraph Finset
open scoped Sym2

/-- The two predicted endpoints are present among the sampled marks. -/
def cut_tree_pred_end {N : ℕ} {ι : Type*} (A : ι → CutTreeBlock N) (a : ι) (j : Bool) :
    cut_tree_active_marks A :=
  ⟨if j then (A a).j else (A a).i, ⟨a,by
    classical
    cases j <;> cases h : (A a).k <;> simp [cut_tree_block_marks,h]⟩⟩

def cut_tree_prediction_edge {N : ℕ} {ι : Type*} (A : ι → CutTreeBlock N) (a : ι) :
    Sym2 (cut_tree_active_marks A) :=
  s(cut_tree_pred_end A a false,cut_tree_pred_end A a true)

theorem cut_tree_active_pred_adj {N : ℕ} {ι : Type*} (A : ι → CutTreeBlock N) (a : ι) :
    (cut_tree_active_graph A).Adj (cut_tree_pred_end A a false) (cut_tree_pred_end A a true) :=
  cut_tree_mark_pred A a

/-- Select a single forest on the sampled labels while retaining the
chosen two-block seed of each component. -/
theorem cut_tree_actual_selection {N : ℕ} {ι : Type} [Fintype ι]
    (A : ι → CutTreeBlock N)
    (hA : ∀ a, ∃ b, a ≠ b ∧
      (cut_tree_block_graph (fun a => cut_tree_block_marks (A a))).Reachable a b) :
    let V := cut_tree_active_marks A
    let G := cut_tree_active_graph A
    let K := cut_tree_block_graph (fun a => cut_tree_block_marks (A a))
    ∃ a b : K.ConnectedComponent → ι,
      (∀ c, K.connectedComponentMk (a c) = c ∧ K.connectedComponentMk (b c) = c ∧ a c ≠ b c ∧
        (cut_tree_prediction_edge A (a c) ≠ cut_tree_prediction_edge A (b c) ∨
          ∀ x, K.connectedComponentMk x = c →
            cut_tree_prediction_edge A x = cut_tree_prediction_edge A (a c))) ∧
      ∃ T : SimpleGraph V, T ≤ G ∧ T.IsAcyclic ∧ T.Reachable = G.Reachable ∧
        ∀ c, T.Adj (cut_tree_pred_end A (a c) false) (cut_tree_pred_end A (a c) true) ∧
          T.Adj (cut_tree_pred_end A (b c) false) (cut_tree_pred_end A (b c) true) := by
  classical
  intro V G K
  choose a b hs using cut_tree_component_seed K (cut_tree_prediction_edge A) hA
  let color := fun x : V => K.connectedComponentMk x.property.choose
  have hcolor (x : V) (t : ι) (hx : x.val ∈ cut_tree_block_marks (A t)) :
      color x = K.connectedComponentMk t := by
    apply Classical.byContradiction
    intro h
    exact Finset.disjoint_left.mp
      (cut_tree_component_marks_disjoint (fun t => cut_tree_block_marks (A t)) h)
      x.property.choose_spec hx
  have he (t : ι) (j : Bool) :
      color (cut_tree_pred_end A t j) = K.connectedComponentMk t := by
    apply hcolor
    classical
    cases j <;> cases h : (A t).k <;> simp [cut_tree_pred_end,cut_tree_block_marks,h]
  let E := fun t => SimpleGraph.edge (cut_tree_pred_end A t false) (cut_tree_pred_end A t true)
  let H := fun c => E (a c) ⊔ E (b c)
  have hle (t : ι) : E t ≤ G := (SimpleGraph.edge_le_iff (G := G)).2 (Or.inr (cut_tree_active_pred_adj A t))
  have hc (c) (x y : V) (hxy : (H c).Adj x y) : color x = c ∧ color y = c := by
    have hh (t) (ht : K.connectedComponentMk t = c) (h : (E t).Adj x y) :
        color x = c ∧ color y = c := by
      rcases ((edge_adj _ _ _ _).mp h).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨(he t false).trans ht,(he t true).trans ht⟩
      · exact ⟨(he t true).trans ht,(he t false).trans ht⟩
    exact hxy.elim (hh _ (hs c).1) (hh _ (hs c).2.1)
  have hneq (t : ι) : cut_tree_pred_end A t false ≠ cut_tree_pred_end A t true :=
    (cut_tree_active_pred_adj A t).ne
  have ha (c) : (H c).IsAcyclic := by
    rcases (hs c).2.2.2 with hd|hd
    · exact cut_tree_two_edge_seed (hneq _) (hneq _) (fun he =>
        hd (Sym2.eq_iff.mpr he).symm)
    · have heq : E (b c) = E (a c) := by
        rcases Sym2.eq_iff.mp (hd _ (hs c).2.1) with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
        · unfold E; rw [h₁,h₂]
        · unfold E; rw [h₁,h₂,SimpleGraph.edge_comm]
      change (E (a c) ⊔ E (b c)).IsAcyclic
      rw [heq,sup_idem]
      have h0 : ¬(⊥ : SimpleGraph V).Reachable (cut_tree_pred_end A (a c) false)
          (cut_tree_pred_end A (a c) true) := by
        generalize hx : cut_tree_pred_end A (a c) false = x
        generalize hy : cut_tree_pred_end A (a c) true = y
        have hne : x ≠ y := hx ▸ hy ▸ hneq (a c)
        rintro ⟨p⟩
        cases p with
        | nil => exact hne rfl
        | cons h _ => exact h
      simpa using (isAcyclic_bot (V := V)).sup_edge_of_not_reachable h0
  have hH : (⨆ c,H c) ≤ G := iSup_le fun c => sup_le (hle _) (hle _)
  obtain ⟨T,hHT,hTG,hT,hreach⟩ := cut_tree_select_seed G (⨆ c,H c) hH
    (cut_tree_seed_union color H ha hc)
  refine ⟨a,b,hs,T,hTG,hT,hreach,fun c => ?_⟩
  have ha' : E (a c) ≤ T := (show E (a c) ≤ H c from le_sup_left).trans
    ((le_iSup H c).trans hHT)
  have hb' : E (b c) ≤ T := (show E (b c) ≤ H c from le_sup_right).trans
    ((le_iSup H c).trans hHT)
  exact ⟨ha' ((edge_adj _ _ _ _).2 ⟨Or.inl ⟨rfl,rfl⟩,hneq _⟩),
    hb' ((edge_adj _ _ _ _).2 ⟨Or.inl ⟨rfl,rfl⟩,hneq _⟩)⟩

end RieszChaos.ProofsB
