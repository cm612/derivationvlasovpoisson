module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.Card

/-!
# Spanning forest and Cayley counts (rev3 `lem:forest` proof, §5.2)

Realises the counting facts used in the proof of Lemma 11 of rev3 (`lem:forest`, L861-872: "choose
a spanning forest, rooting each of its `k ≤ v/2` components ..., choosing the vertices, roots and
parents") and in the time-zero connectivity count of rev3 §5.2 (R3.5.2, L1604-1609, trees on `m` labels); node B.2.6.
Neither count is in Mathlib (`SimpleGraph/Cayley.lean` is about Cayley graphs of groups). The
paper cites the counts without proof.

* `card_labelled_trees`: Cayley's formula, `#{trees on Fin n} = n^{n-2}` (`n ≥ 2`);
* `card_rooted_forests`: the number of forests on `Fin v` each of whose connected components
  contains exactly one vertex of a prescribed root set `R`, `|R| = k`, satisfies
  `v · # = k v^{v-k}` (so `# = k v^{v-k-1}`, the generalised Cayley formula; stated without
  division to avoid `ℕ` subtraction in the exponent);
* `card_forests_le`: the consequence used in Lemma 11: `# ≤ v^{v-k}` (the number of parent
  choices of the non-roots).

Differs from the paper: the paper states no counting lemma; the forms above are the
standard ones, isolated so that Lemma 11 and §5.2 can cite them.

Main declarations: `card_labelled_trees`, `RootedForest`, `card_rooted_forests`,
`card_forests_le`.
-/

@[expose] public section

namespace CoulombCutoff

open Classical in
/-- **Cayley's formula** (R3.5.2, L1607-1609: "at most `N^m m^{m-2}` choices"; B.2.6): the number of labelled trees on
`n ≥ 2` vertices is `n^{n-2}`.

SORRY LEAF, risk H (not in Mathlib; needs a Prüfer bijection or the matrix-tree theorem).
Informal proof (Prüfer): trees on `Fin n` biject with sequences in `Fin n ^ (n-2)`. Remove the
smallest leaf repeatedly, recording its neighbour; conversely decode by joining the smallest
vertex not occurring in the remaining sequence and not yet used. Alternatively (Joyal): count
doubly rooted trees `n² T_n` as endofunctions of `Fin n` (spine permutation with attached
rooted forests), giving `n² T_n = n^n`. Needs leaf-removal induction for `IsTree`
(`IsTree.exists_vert_degree_one_of_nontrivial`, `Connected.induce_compl_singleton_of_degree_eq_one`
are in Mathlib). -/
theorem card_labelled_trees (n : ℕ) (hn : 2 ≤ n) :
    (Finset.univ.filter (fun G : SimpleGraph (Fin n) => G.IsTree)).card = n ^ (n - 2) := by
  sorry

/-- A forest on `Fin v` rooted at `R`: an acyclic graph in which every connected component
contains exactly one vertex of `R` (the spanning forest of the proof of `lem:forest`, whose `k`
components are rooted in the set; B.2.6). -/
def RootedForest {v : ℕ} (R : Finset (Fin v)) (G : SimpleGraph (Fin v)) : Prop :=
  G.IsAcyclic ∧ ∀ x : Fin v, ∃! r, r ∈ R ∧ G.Reachable x r

open Classical in
/-- **Generalised Cayley formula** (B.2.6): the number of forests on `Fin v` rooted at a set `R` of
size `k`, `1 ≤ k ≤ v`, satisfies `v · # = k v^{v-k}`.

SORRY LEAF, risk H (generalised Cayley; not in Mathlib).
Informal proof: forests rooted at `R` correspond to trees on `Fin v ∪ {*}` in which the neighbours
of `*` are exactly `R` (join `*` to every root). The Prüfer code of a labelled tree, with `*` the
last vertex, shows that the number of trees on `v+1` vertices in which `*` has a prescribed
neighbour set of size `k` equals `k v^{v-k-1}` (the code has length `v-1`, the neighbours of `*`
are the entries of `R` forced to appear, the rest is free: `k v^{v-k-1}`). Multiply by `v`. Can
also be derived by induction on `k` from `card_labelled_trees` by contracting roots. -/
theorem card_rooted_forests {v : ℕ} (R : Finset (Fin v)) (hk : 1 ≤ R.card) :
    v * (Finset.univ.filter (fun G : SimpleGraph (Fin v) => RootedForest R G)).card =
      R.card * v ^ (v - R.card) := by
  sorry

open Classical in
/-- **Parent-choice bound** (rev3 Lemma 11 proof, L861-872; B.2.6): the number of forests on `Fin v`
rooted at `R` is at most `v^{v-k}`, `k = |R|` (each non-root chooses a parent).
Proved from `card_rooted_forests` (so it inherits that leaf, risk H). A direct proof, avoiding
Cayley, is the injection `G ↦ (x ↦ parent of x)` into the maps `Fin v ∖ R → Fin v`; it needs
the distance lemma `|dist x r - dist y r| = 1` for adjacent `x y` in an acyclic graph (risk M). -/
theorem card_forests_le {v : ℕ} (R : Finset (Fin v)) :
    (Finset.univ.filter (fun G : SimpleGraph (Fin v) => RootedForest R G)).card ≤
      v ^ (v - R.card) := by
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · simp only [Nat.zero_sub, pow_zero]
    exact Finset.card_le_one.2 (fun a _ b _ => Subsingleton.elim a b)
  rcases Nat.eq_zero_or_pos R.card with h0 | hk
  · have hR : R = ∅ := Finset.card_eq_zero.1 h0
    have : (Finset.univ.filter (fun G : SimpleGraph (Fin v) => RootedForest R G)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro G _ hG
      obtain ⟨r, hr, _⟩ := hG.2 ⟨0, hv⟩
      simp [hR] at hr
    rw [this]; simp
  · have h := card_rooted_forests R hk
    have hkv : R.card ≤ v := by simpa using Finset.card_le_univ R
    have h2 : v * (Finset.univ.filter (fun G : SimpleGraph (Fin v) => RootedForest R G)).card ≤
        v * v ^ (v - R.card) := by
      rw [h]; exact Nat.mul_le_mul_right _ hkv
    exact Nat.le_of_mul_le_mul_left h2 hv

end CoulombCutoff
