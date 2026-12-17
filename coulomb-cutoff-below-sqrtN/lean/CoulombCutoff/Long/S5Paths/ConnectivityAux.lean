module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Data.Set.Card

/-!
# rev3 §5.2: graph facts for the time-zero connectivity count (node B.5.3)

Auxiliary lemmas for `initial_components_small` (rev3 L1605-1609, R3.5.2): a connected component
with at least `k` vertices contains a vertex set of size exactly `k` inducing a connected graph, and
hence a tree on exactly `k` vertices all of whose edges are edges of the graph.

Differs from the paper: the paper counts trees on the whole component and uses Cayley's formula;
here a subtree of the fixed size `m_D` is extracted, so a crude bound on the number of graphs on
`m_D` labels replaces Cayley (the size is a constant).

Main declarations: `exists_connected_subset_card`, `exists_tree_card`.
-/

@[expose] public section

namespace CoulombCutoff

open SimpleGraph

variable {V : Type*}

/-- A connected component with at least `k ≥ 1` vertices contains a finite set of exactly `k`
vertices inducing a connected graph. -/
theorem exists_connected_subset_card (G : SimpleGraph V) (c : G.ConnectedComponent)
    (k : ℕ) (hk : 1 ≤ k) (hkc : k ≤ c.supp.ncard) :
    ∃ s : Finset V, (↑s : Set V) ⊆ c.supp ∧ s.card = k ∧ (G.induce (↑s : Set V)).Connected := by
  classical
  induction k, hk using Nat.le_induction with
  | base =>
    have hpos : 0 < c.supp.ncard := hkc
    obtain ⟨v, hv⟩ := Set.nonempty_of_ncard_ne_zero hpos.ne'
    refine ⟨{v}, by simpa using hv, by simp, ?_⟩
    have : Nonempty (↑(↑({v} : Finset V) : Set V)) := ⟨⟨v, by simp⟩⟩
    have : Subsingleton (↑(↑({v} : Finset V) : Set V)) := ⟨fun a b => by
      apply Subtype.ext
      have ha := a.2
      have hb := b.2
      simp at ha hb
      rw [ha, hb]⟩
    exact ⟨fun u v => by rw [Subsingleton.elim u v]⟩
  | succ k hk ih =>
    obtain ⟨s, hs, hcard, hconn⟩ := ih (by omega)
    have hlt : (↑s : Set V).ncard < c.supp.ncard := by
      rw [Set.ncard_coe_finset]; omega
    obtain ⟨w, hwc, hws⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hlt
    have hsne : s.Nonempty := by
      rw [← Finset.card_pos]; omega
    obtain ⟨x, hx⟩ := hsne
    have hxc : x ∈ c.supp := hs hx
    -- a walk from x to w gives a boundary dart
    have hreach : G.Reachable x w := by
      have h1 := (ConnectedComponent.mem_supp_iff _ _).1 hxc
      have h2 := (ConnectedComponent.mem_supp_iff _ _).1 hwc
      exact ConnectedComponent.exact (h1.trans h2.symm)
    obtain ⟨p⟩ := hreach
    obtain ⟨d, hd, hd1, hd2⟩ := p.exists_boundary_dart (↑s : Set V) (by exact_mod_cast hx) hws
    have hdadj : G.Adj d.fst d.snd := d.adj
    have hd2c : d.snd ∈ c.supp := by
      have h1 := (ConnectedComponent.mem_supp_iff _ _).1 hxc
      have : G.Reachable x d.snd := by
        have := p.dart_snd_mem_support_of_mem_darts hd
        exact ⟨p.takeUntil _ this⟩
      exact (ConnectedComponent.mem_supp_iff _ _).2
        (((ConnectedComponent.eq).2 this).symm.trans h1)
    refine ⟨insert d.snd s, ?_, ?_, ?_⟩
    · intro y hy
      simp only [Finset.coe_insert, Set.mem_insert_iff] at hy
      rcases hy with rfl | hy
      · exact hd2c
      · exact hs hy
    · rw [Finset.card_insert_of_notMem (by exact_mod_cast hd2), hcard]
    · have h := induce_union_connected (G := G) (s := (↑s : Set V)) (t := {d.fst, d.snd})
        hconn.preconnected (induce_pair_connected_of_adj hdadj).preconnected
        ⟨d.fst, hd1, by simp⟩
      have heq : (↑s : Set V) ∪ {d.fst, d.snd} = ↑(insert d.snd s) := by
        ext y
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.coe_insert]
        constructor
        · rintro (h | h | h)
          · right; exact h
          · right; rw [h]; exact_mod_cast hd1
          · left; exact h
        · rintro (h | h)
          · right; right; exact h
          · left; exact h
      rwa [heq] at h

/-- A connected component with at least `k ≥ 1` vertices contains a tree on exactly `k` vertices
all of whose edges are edges of `G`. -/
theorem exists_tree_card (G : SimpleGraph V) (c : G.ConnectedComponent)
    (k : ℕ) (hk : 1 ≤ k) (hkc : k ≤ c.supp.ncard) :
    ∃ s : Finset V, s.card = k ∧ ∃ T : SimpleGraph s, T.IsTree ∧ ∀ a b, T.Adj a b →
      G.Adj (a : V) (b : V) := by
  obtain ⟨s, -, hcard, hconn⟩ := exists_connected_subset_card G c k hk hkc
  obtain ⟨T, hle, hT⟩ := hconn.exists_isTree_le
  refine ⟨s, hcard, T, hT, fun a b hab => ?_⟩
  exact hle hab

end CoulombCutoff
