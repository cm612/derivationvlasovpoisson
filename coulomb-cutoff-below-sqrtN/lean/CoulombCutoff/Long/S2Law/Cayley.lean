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
`n ≥ 2` vertices is `n^{n-2}`. -/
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
size `k`, `1 ≤ k ≤ v`, satisfies `v · # = k v^{v-k}`. -/
theorem card_rooted_forests {v : ℕ} (R : Finset (Fin v)) (hk : 1 ≤ R.card) :
    v * (Finset.univ.filter (fun G : SimpleGraph (Fin v) => RootedForest R G)).card =
      R.card * v ^ (v - R.card) := by
  sorry

open Classical in
/-- **Parent-choice bound** (rev3 Lemma 11 proof, L861-872; B.2.6): the number of forests on `Fin v`
rooted at `R` is at most `v^{v-k}`, `k = |R|` (each non-root chooses a parent). -/
theorem card_forests_le {v : ℕ} (R : Finset (Fin v)) :
    (Finset.univ.filter (fun G : SimpleGraph (Fin v) => RootedForest R G)).card ≤
      v ^ (v - R.card) := by
  sorry

end CoulombCutoff
