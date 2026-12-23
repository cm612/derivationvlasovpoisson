module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Function.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Auxiliary lemmas for the tree incident-sum bound (rev3 Lemma 10, node B.2.4)

Auxiliary lemmas for `tree_incident_sum_le` in `CoulombCutoff.Long.S2Law.Disjoint`
(rev3 L848-849, "for a product on a tree we bound the incident sum by summing from the leaves").

* `disj_sum_update_fiber`: splitting a sum over `Fin r → Fin N` along one coordinate;
* `disj_sum_out_le`: summing out one coordinate on which a weight does not depend, against a
  kernel with column sums at most `ρ`;
* `disj_tree_core`: the rooted bound `∑_{I : I a = i} ∏_{y ∈ S, y ≠ a} (edge factor)
  ≤ N^{r-|S|} ρ^{|S|-1}` for a rooted forest on `S`, by removing a vertex of maximal depth
  (leaf removal);
* `disj_tree_parent`: parent map of a tree rooted at `a` (neighbour closer to `a`; the edges are
  exactly `{x, par x}`, `x ≠ a`, by counting with `IsTree.card_edgeFinset`);
* `disj_tree_root_bound`: the incident sum of the tree-shaped product with root `a` is
  `≤ ρ^{r-1}`;
* `disj_sum_le_sum_image`, `disj_rep`: a covering bound for sums over maps `Fin r → Fin N`
  by sums over coincidence patterns (`I = J ∘ π` with `π` surjective, `J` injective).

Differs from the paper: none in content; the paper's "sum from the leaves" is organised as
induction on the number of remaining vertices, ordered by depth from the root.

Main declarations: `disj_tree_root_bound`, `disj_tree_core`, `disj_tree_parent`.
-/

@[expose] public section

namespace CoulombCutoff

open Finset Function SimpleGraph

variable {r N : ℕ}

/-- Splitting a sum over `Fin r → Fin N` along the value of one coordinate `x`. -/
lemma disj_sum_update_fiber (x : Fin r) (c : Fin N) (F : (Fin r → Fin N) → ℝ) :
    ∑ I, F I = ∑ u : Fin N, ∑ J ∈ univ.filter (fun J : Fin r → Fin N => J x = c),
      F (update J x u) := by
  classical
  rw [← Finset.sum_fiberwise univ (fun I : Fin r → Fin N => I x) F]
  refine Finset.sum_congr rfl fun u _ => ?_
  refine Finset.sum_nbij' (fun I => update I x c) (fun J => update J x u) ?_ ?_ ?_ ?_ ?_
  · intro I hI
    simp only [mem_filter, mem_univ, true_and] at hI ⊢
    simp
  · intro J hJ
    simp only [mem_filter, mem_univ, true_and] at hJ ⊢
    simp
  · intro I hI
    simp only [mem_filter, mem_univ, true_and] at hI
    simp [update_idem, ← hI]
  · intro J hJ
    simp only [mem_filter, mem_univ, true_and] at hJ
    simp [update_idem, ← hJ]
  · intro I hI
    simp only [mem_filter, mem_univ, true_and] at hI
    simp [update_idem, ← hI]

/-- Summing out one coordinate `x` of a function `G` which does not depend on it, against a
kernel `H` whose sums over the first argument are at most `ρ`: `N ∑ G H ≤ ρ ∑ G`. -/
lemma disj_sum_out_le (x b : Fin r) (hb : b ≠ x) (G : (Fin r → Fin N) → ℝ)
    (hG0 : ∀ I, 0 ≤ G I)
    (hGi : ∀ I u, G (update I x u) = G I) (H : Fin N → Fin N → ℝ)
    (ρ : ℝ) (hH : ∀ v, ∑ u, H u v ≤ ρ) (c : Fin N) :
    (N : ℝ) * ∑ I, G I * H (I x) (I b) ≤ ρ * ∑ I, G I := by
  classical
  set A := univ.filter (fun J : Fin r → Fin N => J x = c) with hA
  have h1 : ∑ I, G I * H (I x) (I b) = ∑ J ∈ A, G J * (∑ u, H u (J b)) := by
    rw [disj_sum_update_fiber x c]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [hGi, update_self, update_of_ne hb]
  have h2 : ∑ I, G I = (N : ℝ) * ∑ J ∈ A, G J := by
    rw [disj_sum_update_fiber x c]
    simp only [hGi]
    rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h3 : ∑ J ∈ A, G J * (∑ u, H u (J b)) ≤ ∑ J ∈ A, G J * ρ :=
    Finset.sum_le_sum fun J _ => mul_le_mul_of_nonneg_left (hH (J b)) (hG0 J)
  have h4 : ∑ J ∈ A, G J * ρ = ρ * ∑ J ∈ A, G J := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun J _ => mul_comm _ _
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  rw [h1, h2]
  have h5 := mul_le_mul_of_nonneg_left (h3.trans h4.le) hN
  calc (N : ℝ) * ∑ J ∈ A, G J * (∑ u, H u (J b)) ≤ N * (ρ * ∑ J ∈ A, G J) := h5
    _ = ρ * ((N : ℝ) * ∑ J ∈ A, G J) := by ring

/-- Base case of the count: `#{I : Fin r → Fin N | I a = i} = N^{r-1}`. -/
lemma disj_card_fun_eval (a : Fin r) (i : Fin N) :
    (univ.filter (fun I : Fin r → Fin N => I a = i)).card = N ^ (r - 1) := by
  classical
  have hset : univ.filter (fun I : Fin r → Fin N => I a = i) =
      Fintype.piFinset (fun y : Fin r => if y = a then {i} else univ) := by
    ext I
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h y
      split_ifs with hy
      · subst hy; simp [h]
      · simp
    · intro h
      simpa using h a
  rw [hset, Fintype.card_piFinset]
  have hy : ∀ y : Fin r, #(if y = a then ({i} : Finset (Fin N)) else univ) =
      if y = a then 1 else N := by
    intro y
    split_ifs <;> simp
  rw [Finset.prod_congr rfl (fun y _ => hy y), Finset.prod_ite]
  have hc : (univ.filter (fun y : Fin r => ¬ y = a)).card = r - 1 := by
    rw [show (univ.filter fun y : Fin r => ¬ y = a) = univ.erase a from by ext; simp]
    rw [card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]
  simp only [Finset.prod_const_one, Finset.prod_const, one_mul]
  rw [hc]

/-- Rooted tree bound: summing `∏_{y ≠ a, y ∈ S}` over `I` with `I a = i` (the parent-edge
factors of a rooted forest on `S`, each child summed out along the leaves). -/
lemma disj_tree_core (a : Fin r) (par : Fin r → Fin r) (rk : Fin r → ℕ)
    (F : Fin r → Fin N → Fin N → ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hpar : ∀ x, x ≠ a → rk (par x) < rk x) (hF0 : ∀ x u v, 0 ≤ F x u v)
    (hFs : ∀ x, x ≠ a → ∀ v, ∑ u, F x u v ≤ ρ) (i : Fin N) :
    ∀ m : ℕ, ∀ S : Finset (Fin r), S.card = m + 1 → a ∈ S →
      ∑ I : Fin r → Fin N, (if I a = i then ∏ y ∈ S.erase a, F y (I y) (I (par y)) else 0)
        ≤ (N : ℝ) ^ (r - (m + 1)) * ρ ^ m := by
  classical
  intro m
  induction m with
  | zero =>
    intro S hS ha
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.1 hS
    rw [Finset.mem_singleton] at ha
    subst ha
    rw [Finset.erase_singleton]
    simp only [Finset.prod_empty]
    rw [Finset.sum_boole, disj_card_fun_eval]
    simp
  | succ m ih =>
    intro S hS ha
    have hne : (S.erase a).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem ha]; omega
    obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image (S.erase a) rk hne
    have hxa : x ≠ a := (mem_erase.1 hx).1
    have hxS : x ∈ S := (mem_erase.1 hx).2
    have hS'card : (S.erase x).card = m + 1 := by
      rw [Finset.card_erase_of_mem hxS]; omega
    have haS' : a ∈ S.erase x := mem_erase.2 ⟨hxa.symm, ha⟩
    have hparx : ∀ y ∈ (S.erase x).erase a, par y ≠ x := by
      intro y hy h
      obtain ⟨hya, hyS'⟩ := mem_erase.1 hy
      have hyS : y ∈ S.erase a := mem_erase.2 ⟨hya, (mem_erase.1 hyS').2⟩
      have h1 := hmax y hyS
      have h2 := hpar y hya
      rw [h] at h2
      omega
    have hpxx : par x ≠ x := by
      intro h
      have := hpar x hxa
      rw [h] at this
      omega
    set G : (Fin r → Fin N) → ℝ := fun I =>
      if I a = i then ∏ y ∈ (S.erase x).erase a, F y (I y) (I (par y)) else 0 with hG
    have hsplit : ∀ I : Fin r → Fin N,
        (if I a = i then ∏ y ∈ S.erase a, F y (I y) (I (par y)) else 0) =
          G I * F x (I x) (I (par x)) := by
      intro I
      have hp : ∏ y ∈ S.erase a, F y (I y) (I (par y)) =
          F x (I x) (I (par x)) * ∏ y ∈ (S.erase x).erase a, F y (I y) (I (par y)) := by
        rw [← Finset.mul_prod_erase (S.erase a) _ hx, Finset.erase_right_comm]
      rw [hp, hG]
      by_cases h : I a = i
      · simp only [h, ite_true]; ring
      · simp only [h, ite_false]; ring
    have hGi : ∀ I u, G (update I x u) = G I := by
      intro I u
      have hax : a ≠ x := hxa.symm
      simp only [hG, update_of_ne hax]
      by_cases h : I a = i
      · simp only [h, ite_true]
        refine Finset.prod_congr rfl fun y hy => ?_
        have hyx : y ≠ x := (mem_erase.1 (mem_erase.1 hy).2).1
        rw [update_of_ne hyx, update_of_ne (hparx y hy)]
      · simp only [h, ite_false]
    have hG0 : ∀ I, 0 ≤ G I := by
      intro I
      simp only [hG]
      split_ifs
      · exact Finset.prod_nonneg fun y _ => hF0 _ _ _
      · exact le_rfl
    have hkey := disj_sum_out_le x (par x) hpxx G hG0 hGi (F x) ρ (hFs x hxa) i
    have hIH := ih (S.erase x) hS'card haS'
    have hNpos : (0 : ℝ) < N := by exact_mod_cast i.pos
    have hSr : S.card ≤ r := by
      have := Finset.card_le_univ S
      simpa using this
    have e1 : (N : ℝ) ^ (r - (m + 1)) = N * (N : ℝ) ^ (r - (m + 1 + 1)) := by
      rw [← pow_succ']; congr 1; omega
    have hT : (N : ℝ) * ∑ I : Fin r → Fin N,
        (if I a = i then ∏ y ∈ S.erase a, F y (I y) (I (par y)) else 0)
        ≤ (N : ℝ) * ((N : ℝ) ^ (r - (m + 1 + 1)) * ρ ^ (m + 1)) := by
      have hsum : ∑ I : Fin r → Fin N,
          (if I a = i then ∏ y ∈ S.erase a, F y (I y) (I (par y)) else 0)
          = ∑ I, G I * F x (I x) (I (par x)) :=
        Finset.sum_congr rfl fun I _ => hsplit I
      rw [hsum]
      calc (N : ℝ) * ∑ I, G I * F x (I x) (I (par x)) ≤ ρ * ∑ I, G I := hkey
        _ ≤ ρ * ((N : ℝ) ^ (r - (m + 1)) * ρ ^ m) := mul_le_mul_of_nonneg_left hIH hρ
        _ = (N : ℝ) * ((N : ℝ) ^ (r - (m + 1 + 1)) * ρ ^ (m + 1)) := by
          rw [e1]; ring
    have := le_of_mul_le_mul_left hT hNpos
    exact this

/-- Parent structure of a tree rooted at `a`: every `x ≠ a` has a neighbour `par x` strictly
closer to `a`, distinct non-root vertices give distinct edges `s(x, par x)`, and every edge is of
this form. -/
lemma disj_tree_parent (G : SimpleGraph (Fin r)) (hG : G.IsTree) (a : Fin r) :
    ∃ par : Fin r → Fin r,
      (∀ x, x ≠ a → G.Adj x (par x) ∧ G.dist (par x) a < G.dist x a) ∧
      (∀ x y, x ≠ a → y ≠ a → s(x, par x) = s(y, par y) → x = y) ∧
      (∀ u v, G.Adj u v →
        ∃ x, x ≠ a ∧ ((u = x ∧ v = par x) ∨ (u = par x ∧ v = x))) := by
  classical
  have hex : ∀ x, x ≠ a → ∃ u, G.Adj x u ∧ G.dist u a < G.dist x a := by
    intro x hx
    obtain ⟨p, hp⟩ := (hG.connected.preconnected x a).exists_walk_length_eq_dist
    cases p with
    | nil => exact absurd rfl hx
    | cons h q =>
      refine ⟨_, h, ?_⟩
      have := SimpleGraph.dist_le q
      rw [SimpleGraph.Walk.length_cons] at hp
      omega
  choose! par hadj hlt using hex
  have hlt' : ∀ x, x ≠ a → G.dist (par x) a < G.dist x a := hlt
  have hpne : ∀ x, x ≠ a → par x ≠ x := by
    intro x hx h
    have := hlt' x hx
    rw [h] at this
    exact lt_irrefl _ this
  have hinj : ∀ x y, x ≠ a → y ≠ a → s(x, par x) = s(y, par y) → x = y := by
    intro x y hx hy hxy
    rcases Sym2.eq_iff.1 hxy with h | h
    · exact h.1
    · exfalso
      have h1 := hlt' x hx
      have h2 := hlt' y hy
      rw [← h.1] at h2
      rw [h.2] at h1
      omega
  refine ⟨par, fun x hx => ⟨hadj x hx, hlt' x hx⟩, hinj, ?_⟩
  intro u v huv
  have hinjOn : Set.InjOn (fun x => s(x, par x)) ↑(univ.erase a) := by
    intro x hx y hy hxy
    exact hinj x y (mem_erase.1 (Finset.mem_coe.1 hx)).1 (mem_erase.1 (Finset.mem_coe.1 hy)).1 hxy
  have hmaps : ∀ x ∈ univ.erase a, s(x, par x) ∈ G.edgeFinset := by
    intro x hx
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact hadj x (mem_erase.1 hx).1
  have hcardE : G.edgeFinset.card + 1 = r := by
    have := hG.card_edgeFinset
    simpa using this
  have himg : (univ.erase a).image (fun x => s(x, par x)) = G.edgeFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      obtain ⟨x, hx, rfl⟩ := mem_image.1 he
      exact hmaps x hx
    · rw [card_image_of_injOn hinjOn, card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]
      have := a.pos
      omega
  have he : s(u, v) ∈ G.edgeFinset := by
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact huv
  rw [← himg] at he
  obtain ⟨x, hx, hxe⟩ := mem_image.1 he
  refine ⟨x, (mem_erase.1 hx).1, ?_⟩
  rcases Sym2.eq_iff.1 hxe with h | h
  · exact Or.inl ⟨h.1.symm, h.2.symm⟩
  · exact Or.inr ⟨h.2.symm, h.1.symm⟩

/-- The oriented edge `{x, par x}` (smaller label first). -/
def disjOrientEdge (par : Fin r → Fin r) (x : Fin r) : Fin r × Fin r :=
  if x < par x then (x, par x) else (par x, x)

/-- The weight attached to the edge `{x, par x}`, as a function of `I x` and `I (par x)`. -/
def disjTreeWeight (k : Fin N → Fin N → ℝ) (par : Fin r → Fin r) (x : Fin r) (u v : Fin N) :
    ℝ :=
  if x < par x then k u v else k v u

open Classical in
/-- Incident sum for a root `a` of a tree: the tree-shaped product, with `I a = i`, is bounded
by `ρ^{r-1}`. -/
lemma disj_tree_root_bound (G : SimpleGraph (Fin r)) (hG : G.IsTree) (k : Fin N → Fin N → ℝ)
    (hk : ∀ i j, 0 ≤ k i j) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hrow : ∀ i, ∑ j, k i j ≤ ρ) (hcol : ∀ i, ∑ j, k j i ≤ ρ) (i : Fin N)
    (a : Fin r) :
    ∑ I : Fin r → Fin N, (if I a = i then ∏ ab ∈ Finset.univ.filter
        (fun ab : Fin r × Fin r => G.Adj ab.1 ab.2 ∧ ab.1 < ab.2), k (I ab.1) (I ab.2) else 0)
      ≤ ρ ^ (r - 1) := by
  obtain ⟨par, hpar, hinj, hcov⟩ := disj_tree_parent G hG a
  have hpne : ∀ x, x ≠ a → par x ≠ x := by
    intro x hx h
    have := hpar x hx
    rw [h] at this
    exact lt_irrefl _ this.2
  have hdist : ∀ x, x ≠ a → G.dist (par x) a < G.dist x a := fun x hx => (hpar x hx).2
  have hprod : ∀ I : Fin r → Fin N,
      ∏ ab ∈ Finset.univ.filter (fun ab : Fin r × Fin r => G.Adj ab.1 ab.2 ∧ ab.1 < ab.2),
        k (I ab.1) (I ab.2) =
          ∏ x ∈ Finset.univ.erase a, disjTreeWeight k par x (I x) (I (par x)) := by
    intro I
    symm
    refine Finset.prod_bij (fun x _ => disjOrientEdge par x) ?_ ?_ ?_ ?_
    · intro x hx
      have hxa := (mem_erase.1 hx).1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, disjOrientEdge]
      split_ifs with h
      · exact ⟨(hpar x hxa).1, h⟩
      · exact ⟨((hpar x hxa).1).symm, lt_of_le_of_ne (not_lt.1 h) (hpne x hxa)⟩
    · intro x hx y hy hxy
      have hxa := (mem_erase.1 hx).1
      have hya := (mem_erase.1 hy).1
      have key : ∀ z, z ≠ a →
          s((disjOrientEdge par z).1, (disjOrientEdge par z).2) = s(z, par z) := by
        intro z _
        unfold disjOrientEdge
        split_ifs
        · rfl
        · exact Sym2.eq_swap
      apply hinj x y hxa hya
      rw [← key x hxa, ← key y hya]
      have hxy' : disjOrientEdge par x = disjOrientEdge par y := hxy
      rw [hxy']
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨x, hxa, hx⟩ := hcov p.1 p.2 hp.1
      refine ⟨x, mem_erase.2 ⟨hxa, mem_univ x⟩, ?_⟩
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2] at hp
        unfold disjOrientEdge
        rw [if_pos hp.2]
        exact Prod.ext h1.symm h2.symm
      · rw [h1, h2] at hp
        unfold disjOrientEdge
        rw [if_neg (not_lt.2 hp.2.le)]
        exact Prod.ext h1.symm h2.symm
    · intro x hx
      have hxa := (mem_erase.1 hx).1
      unfold disjTreeWeight disjOrientEdge
      by_cases h : x < par x
      · simp only [h, ite_true]
      · simp only [h, ite_false]
  have hF0 : ∀ x u v, 0 ≤ disjTreeWeight k par x u v := by
    intro x u v
    unfold disjTreeWeight
    split_ifs
    · exact hk _ _
    · exact hk _ _
  have hFs : ∀ x, x ≠ a → ∀ v, ∑ u, disjTreeWeight k par x u v ≤ ρ := by
    intro x _ v
    unfold disjTreeWeight
    by_cases h : x < par x
    · simp only [h, ite_true]; exact hcol v
    · simp only [h, ite_false]; exact hrow v
  have hcard : (Finset.univ : Finset (Fin r)).card = (r - 1) + 1 := by
    have := a.pos
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  have hsum := disj_tree_core a par (fun x => G.dist x a) (disjTreeWeight k par) ρ hρ
    (fun x hx => hdist x hx) hF0 hFs i (r - 1) Finset.univ hcard (Finset.mem_univ a)
  calc ∑ I : Fin r → Fin N, (if I a = i then ∏ ab ∈ Finset.univ.filter
        (fun ab : Fin r × Fin r => G.Adj ab.1 ab.2 ∧ ab.1 < ab.2), k (I ab.1) (I ab.2) else 0)
      = ∑ I : Fin r → Fin N, (if I a = i then ∏ x ∈ Finset.univ.erase a,
          disjTreeWeight k par x (I x) (I (par x)) else 0) :=
        Finset.sum_congr rfl fun I _ => by simp only [hprod I]
    _ ≤ (N : ℝ) ^ (r - ((r - 1) + 1)) * ρ ^ (r - 1) := hsum
    _ = ρ ^ (r - 1) := by
        have : r - ((r - 1) + 1) = 0 := by have := a.pos; omega
        rw [this, pow_zero, one_mul]


/-- A nonnegative sum over a finite type is bounded by the sum over any finset `B` covering it
through `φ`. -/
lemma disj_sum_le_sum_image {α β : Type*} [Fintype α] [DecidableEq β] (φ : β → α)
    (B : Finset β) (hφ : ∀ a, ∃ b ∈ B, φ b = a) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ a, f a ≤ ∑ b ∈ B, f (φ b) := by
  choose g hgB hgφ using hφ
  have hinj : Function.Injective g := fun a a' h => by rw [← hgφ a, ← hgφ a', h]
  calc ∑ a, f a = ∑ a, f (φ (g a)) := Finset.sum_congr rfl fun a _ => by rw [hgφ a]
    _ = ∑ b ∈ univ.image g, f (φ b) :=
        (Finset.sum_image (f := fun b => f (φ b)) (fun a _ a' _ h => hinj h)).symm
    _ ≤ ∑ b ∈ B, f (φ b) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro b hb
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hb
          exact hgB a
        · intro b _ _
          exact hf _

/-- Every map `I : Fin r → Fin N` (with `r ≥ 1`) is `J ∘ π` for a surjection `π` onto
`Fin (t+1)` with `t < r` and an injective `J : Fin (t+1) → Fin N` (its coincidence pattern). -/
lemma disj_rep {r N : ℕ} (hr : 1 ≤ r) (I : Fin r → Fin N) :
    ∃ t : Fin r, ∃ π : Fin r → Fin (t.1 + 1), Function.Surjective π ∧
      ∃ J : Fin (t.1 + 1) → Fin N, Function.Injective J ∧ J ∘ π = I := by
  classical
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  set S : Finset (Fin N) := Finset.univ.image I with hS
  have hSne : S.Nonempty := Finset.Nonempty.image Finset.univ_nonempty I
  have hm1 : 1 ≤ S.card := Finset.card_pos.2 hSne
  have hmr : S.card ≤ r := by
    calc S.card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
      _ = r := by simp
  let e : Fin S.card ↪o Fin N := S.orderEmbOfFin rfl
  have hrange : ∀ z, e z ∈ S := fun z => by
    have : e z ∈ Set.range e := Set.mem_range_self z
    rw [show Set.range e = (S : Set (Fin N)) from Finset.range_orderEmbOfFin S rfl] at this
    exact_mod_cast this
  let t : Fin r := ⟨S.card - 1, by omega⟩
  have htm : t.1 + 1 = S.card := by
    show S.card - 1 + 1 = S.card
    omega
  let J : Fin (t.1 + 1) → Fin N := fun k => e ⟨k.1, by have := k.2; omega⟩
  have hJinj : Function.Injective J := by
    intro k k' h
    have h2 := e.injective h
    have h3 : k.1 = k'.1 := by simpa using congrArg Fin.val h2
    exact Fin.ext h3
  have hJmem : ∀ k, J k ∈ S := fun k => hrange _
  have hJS : ∀ y ∈ S, ∃ k, J k = y := by
    intro y hy
    have : y ∈ Set.range e := by
      rw [show Set.range e = (S : Set (Fin N)) from Finset.range_orderEmbOfFin S rfl]
      exact_mod_cast hy
    obtain ⟨z, rfl⟩ := this
    exact ⟨⟨z.1, by omega⟩, rfl⟩
  have hI : ∀ b, I b ∈ S := fun b => Finset.mem_image_of_mem I (Finset.mem_univ b)
  choose π hπ using fun b => hJS (I b) (hI b)
  refine ⟨t, π, ?_, J, hJinj, funext fun b => hπ b⟩
  intro k
  obtain ⟨b, _, hb⟩ := Finset.mem_image.1 (hJmem k)
  exact ⟨b, hJinj (by rw [hπ b]; exact hb)⟩

end CoulombCutoff
