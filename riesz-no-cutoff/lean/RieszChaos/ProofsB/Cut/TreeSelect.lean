module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric

@[expose] public section
namespace RieszChaos.ProofsB
open SimpleGraph

/-- The selected acyclic seed edges extend simultaneously in every
connected component. -/
theorem cut_tree_select_seed {V : Type*} (G H : SimpleGraph V) (hle : H ≤ G)
    (hH : H.IsAcyclic) :
    ∃ T : SimpleGraph V, H ≤ T ∧ T ≤ G ∧ T.IsAcyclic ∧ T.Reachable = G.Reachable :=
  G.exists_isAcyclic_reachable_eq_le_of_le_of_isAcyclic hle hH

/-- Orient the edges of an acyclic graph toward chosen component roots.
The depth is bounded by the number of sampled labels. -/
theorem cut_tree_select_orient {V : Type*} [Fintype V] (G : SimpleGraph V) (hg : G.IsAcyclic)
    (root : V → V) (hr : ∀ x, G.Reachable x (root x))
    (hc : ∀ x y, G.Reachable x y → root x = root y) :
    ∃ (parent : V → V) (depth : V → ℕ),
      (∀ x, depth x ≤ Fintype.card V) ∧
      (∀ x, depth x = 0 ↔ x = root x) ∧
      (∀ x, 0 < depth x → depth (parent x) < depth x) ∧
      ∀ x y, G.Adj x y ↔ (0 < depth x ∧ parent x = y) ∨ (0 < depth y ∧ parent y = x) := by
  classical
  let d := fun x => G.dist x (root x)
  have hd (x : V) : d x = 0 ↔ x = root x := (hr x).dist_eq_zero_iff
  have hb (x : V) : d x ≤ Fintype.card V := by
    obtain ⟨p,hpath,hp⟩ := (hr x).exists_path_of_dist
    have hle : p.support.toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
    rw [List.toFinset_card_of_nodup hpath.support_nodup,Walk.length_support,hp] at hle
    exact (Nat.le_succ _).trans hle
  have hnext (x y : V) (p : G.Walk x y) (hp : p.length = G.dist x y)
      (hx : 0 < G.dist x y) : ∃ z, G.Adj x z ∧ G.dist z y < G.dist x y := by
    cases p with
    | nil => simp at hx
    | cons hadj q =>
      refine ⟨_,hadj,?_⟩
      have hq := G.dist_le q
      simp only [Walk.length_cons] at hp
      omega
  have hstep (x : V) (hx : 0 < d x) : ∃ y, G.Adj x y ∧ d y < d x := by
    obtain ⟨p,hp⟩ := (hr x).exists_walk_length_eq_dist
    obtain ⟨y,hy,hlt⟩ := hnext x (root x) p hp hx
    refine ⟨y,hy,?_⟩
    change G.dist y (root y) < d x
    rw [← hc _ _ hy.reachable]
    exact hlt
  let f := fun x => if hx : 0 < d x then (hstep x hx).choose else x
  have hf (x : V) (hx : 0 < d x) : G.Adj x (f x) ∧ d (f x) < d x := by
    simp only [f,dite_eq_left hx]
    exact (hstep x hx).choose_spec
  let S := SimpleGraph.fromRel (fun x y => 0 < d x ∧ f x = y)
  have hs : S ≤ G := by
    intro x y hxy
    change (_ ∧ _) at hxy
    rcases hxy.2 with ⟨hx,rfl⟩ | ⟨hy,rfl⟩
    · exact (hf _ hx).1
    · exact (hf _ hy).1.symm
  have hpath (k : ℕ) (x : V) (hk : d x = k) : S.Reachable x (root x) := by
    induction k using Nat.strong_induction_on generalizing x with
    | ind k ih =>
      by_cases hx : d x = 0
      · rw [← (hd _).1 hx]
      have hx' : 0 < d x := Nat.pos_of_ne_zero hx
      have hn := hf x hx'
      have ha : S.Adj x (f x) :=
        (SimpleGraph.fromRel_adj _ _ _).2 ⟨hn.1.ne,Or.inl ⟨hx',rfl⟩⟩
      have hlt : d (f x) < k := hk ▸ hn.2
      have hp := ih _ hlt (f x) rfl
      rw [← hc _ _ hn.1.reachable] at hp
      exact ha.reachable.trans hp
  have heq : S.Reachable = G.Reachable := by
    ext x y
    exact ⟨fun h => h.mono hs,fun h =>
      (hpath _ x rfl).trans (show S.Reachable (root x) y from hc x y h ▸ (hpath _ y rfl).symm)⟩
  have hmax := (G.maximal_isAcyclic_iff_reachable_eq hs (hg.anti hs)).2 heq
  have hSG : S = G := le_antisymm hs (hmax.le_of_ge ⟨le_rfl,hg⟩ hs)
  refine ⟨f,d,hb,hd,fun x hx => (hf x hx).2,fun x y => ?_⟩
  rw [← hSG, SimpleGraph.fromRel_adj]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  rcases h with ⟨hx,rfl⟩ | ⟨hy,rfl⟩
  · exact (hf _ hx).1.ne
  · exact (hf _ hy).1.ne.symm

end RieszChaos.ProofsB
