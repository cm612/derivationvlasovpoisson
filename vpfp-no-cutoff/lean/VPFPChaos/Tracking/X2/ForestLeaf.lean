module

public import VPFPChaos.Tracking.X2.ZForest
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Fin.Basic

/-!
# X2 forest combinatorics: leaf removal encoding of forests

This file supplies the deterministic combinatorial part of the `Z_*` moment
estimate: every finite graph has a spanning forest, every forest has a leaf-removal
order (an `trkX2_OrientedForest`) whose edge list is exactly its edge set, and the
product of the close-pair weights along that leaf order integrates to at most
`β ^ (number of edges)` by the existing leaf-integration theorem
`trkX2_forest_integral_le`.  The no-isolated-vertex counting inequality
`|support| ≤ 2 * #edges` is also recorded.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open CoulombCutoff MeasureTheory ProbabilityTheory Set Classical
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- A deterministic leaf-removal encoding of a rooted forest on `V`: `l t` is the leaf
removed at step `t`, `p t` is its parent, `l` is injective, and no parent has already
been removed at a step `≤ t`. -/
structure trkX2_OrientedForest (V : Type*) [DecidableEq V] where
  m : ℕ
  l : Fin m → V
  p : Fin m → V
  linj : Function.Injective l
  parent_ok : ∀ t s : Fin m, s ≤ t → p t ≠ l s

namespace trkX2_OrientedForest

variable {V : Type*} [DecidableEq V]

/-- The unordered edge attached to step `t`. -/
noncomputable def edgeMap (e : trkX2_OrientedForest V) : Fin e.m → Sym2 V :=
  fun t => s(e.l t, e.p t)

/-- The set of edges of a leaf-removal encoding. -/
noncomputable def edgeFinset (e : trkX2_OrientedForest V) : Finset (Sym2 V) :=
  Finset.univ.image e.edgeMap

lemma edgeMap_injective (e : trkX2_OrientedForest V) : Function.Injective e.edgeMap := by
  intro t u h
  by_contra htu
  simp only [edgeMap] at h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨hl, _hp⟩ | ⟨hl, hp⟩
  · exact htu (e.linj hl)
  · rcases lt_or_gt_of_ne htu with hlt | hgt
    · exact e.parent_ok u t hlt.le hl.symm
    · exact e.parent_ok t u hgt.le hp

lemma edgeFinset_card (e : trkX2_OrientedForest V) : e.edgeFinset.card = e.m := by
  rw [edgeFinset, Finset.card_image_of_injective _ e.edgeMap_injective]
  simp

end trkX2_OrientedForest

/-- The representative root of the connected component of `v` in `F`. -/
noncomputable def trkX2_rootOf {V : Type*} (F : SimpleGraph V) (v : V) : V :=
  Quot.out (show Quot F.Reachable from F.connectedComponentMk v)

lemma trkX2_rootOf_spec {V : Type*} (F : SimpleGraph V) (v : V) :
    F.connectedComponentMk (trkX2_rootOf F v) = F.connectedComponentMk v :=
  Quot.out_eq (show Quot F.Reachable from F.connectedComponentMk v)

lemma trkX2_rootOf_reachable {V : Type*} (F : SimpleGraph V) (v : V) :
    F.Reachable (trkX2_rootOf F v) v := by
  exact (SimpleGraph.ConnectedComponent.eq).mp (trkX2_rootOf_spec F v)

lemma trkX2_rootOf_eq_of_reachable {V : Type*} {F : SimpleGraph V} {u v : V}
    (h : F.Reachable u v) : trkX2_rootOf F u = trkX2_rootOf F v := by
  have hc : F.connectedComponentMk u = F.connectedComponentMk v :=
    SimpleGraph.ConnectedComponent.sound h
  exact congrArg Quot.out hc

/-- Distance from the representative root of the component of `v`. -/
noncomputable def trkX2_depth {V : Type*} (F : SimpleGraph V) (v : V) : ℕ :=
  F.dist (trkX2_rootOf F v) v

lemma trkX2_exists_parent {V : Type*} (F : SimpleGraph V) (v : V)
    (hv : v ≠ trkX2_rootOf F v) :
    ∃ u : V, F.Adj v u ∧ trkX2_depth F u + 1 = trkX2_depth F v := by
  have hreach : F.Reachable (trkX2_rootOf F v) v := trkX2_rootOf_reachable F v
  have hne : trkX2_rootOf F v ≠ v := Ne.symm hv
  have hpos : 0 < trkX2_depth F v := hreach.pos_dist_of_ne hne
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  have hp_len : p.length = trkX2_depth F v := hp
  have hpnil : ¬ p.Nil := by
    intro hnil
    have hlen0 : p.length = 0 := hnil.length_eq_zero
    omega
  let u : V := p.penultimate
  have hadj_uv : F.Adj u v := p.adj_penultimate hpnil
  have hadj_vu : F.Adj v u := hadj_uv.symm
  have hroot_u : trkX2_rootOf F u = trkX2_rootOf F v :=
    trkX2_rootOf_eq_of_reachable hadj_uv.reachable
  refine ⟨u, hadj_vu, ?_⟩
  have hle : F.dist (trkX2_rootOf F v) u ≤ trkX2_depth F v - 1 := by
    calc F.dist (trkX2_rootOf F v) u
        ≤ p.dropLast.length := F.dist_le p.dropLast
      _ = p.length - 1 := SimpleGraph.Walk.length_dropLast p
      _ = trkX2_depth F v - 1 := by rw [hp_len]
  have hreach_ru : F.Reachable (trkX2_rootOf F v) u := by
    rw [← hroot_u]
    exact trkX2_rootOf_reachable F u
  obtain ⟨q, hq⟩ := hreach_ru.exists_walk_length_eq_dist
  have hge : trkX2_depth F v ≤ F.dist (trkX2_rootOf F v) u + 1 := by
    calc trkX2_depth F v
        ≤ (q.concat hadj_uv).length := F.dist_le (q.concat hadj_uv)
      _ = q.length + 1 := SimpleGraph.Walk.length_concat q hadj_uv
      _ = F.dist (trkX2_rootOf F v) u + 1 := by rw [hq]
  have hdepth : trkX2_depth F u = F.dist (trkX2_rootOf F v) u := by
    unfold trkX2_depth
    rw [hroot_u]
  rw [hdepth]
  omega

/-- The chosen parent of `v` in its component: a neighbour one step closer to the root;
for a root it is the root itself. -/
noncomputable def trkX2_parent {V : Type*} (F : SimpleGraph V) (v : V) : V :=
  if hv : v = trkX2_rootOf F v then v
  else Classical.choose (trkX2_exists_parent F v hv)

lemma trkX2_parent_adj {V : Type*} {F : SimpleGraph V} {v : V}
    (hv : v ≠ trkX2_rootOf F v) : F.Adj v (trkX2_parent F v) := by
  unfold trkX2_parent
  rw [dif_neg hv]
  exact (Classical.choose_spec (trkX2_exists_parent F v hv)).1

lemma trkX2_depth_parent {V : Type*} {F : SimpleGraph V} {v : V}
    (hv : v ≠ trkX2_rootOf F v) :
    trkX2_depth F (trkX2_parent F v) + 1 = trkX2_depth F v := by
  unfold trkX2_parent
  rw [dif_neg hv]
  exact (Classical.choose_spec (trkX2_exists_parent F v hv)).2

/-- The vertices of `V` which are not the chosen root of their component. -/
noncomputable def trkX2_nonrootFinset {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) : Finset V :=
  Finset.univ.filter fun v => v ≠ trkX2_rootOf F v

lemma trkX2_rootset_card {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) :
    (Finset.univ.filter fun v : V => v = trkX2_rootOf F v).card =
      Nat.card F.ConnectedComponent := by
  classical
  have : Fintype F.ConnectedComponent := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  let f : F.ConnectedComponent → V := fun c =>
    Quot.out (show Quot F.Reachable from c)
  have hset : (Finset.univ.filter fun v : V => v = trkX2_rootOf F v) =
      Finset.univ.image f := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hv
      refine ⟨F.connectedComponentMk v, ?_⟩
      change trkX2_rootOf F v = v
      exact hv.symm
    · rintro ⟨c, hcv⟩
      have hc : F.connectedComponentMk
          (Quot.out (show Quot F.Reachable from c)) = c :=
        Quot.out_eq (show Quot F.Reachable from c)
      have hroot : trkX2_rootOf F
          (Quot.out (show Quot F.Reachable from c)) =
          Quot.out (show Quot F.Reachable from c) := by
        unfold trkX2_rootOf
        rw [hc]
      rw [← hcv]
      exact hroot.symm
  have hf : Function.Injective f := by
    intro c d h
    have h' : Quot.out (show Quot F.Reachable from c) =
        Quot.out (show Quot F.Reachable from d) := h
    calc c = F.connectedComponentMk (Quot.out (show Quot F.Reachable from c)) :=
          (Quot.out_eq (show Quot F.Reachable from c)).symm
      _ = F.connectedComponentMk (Quot.out (show Quot F.Reachable from d)) := by rw [h']
      _ = d := Quot.out_eq (show Quot F.Reachable from d)
  rw [hset, Finset.card_image_of_injective _ hf, Finset.card_univ]

lemma trkX2_nonrootFinset_card {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) (hF : F.IsAcyclic) :
    (trkX2_nonrootFinset F).card = F.edgeFinset.card := by
  classical
  let R : Finset V := Finset.univ.filter fun v : V => v = trkX2_rootOf F v
  have hsplit : (trkX2_nonrootFinset F).card + R.card = Fintype.card V := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset V)) (p := fun v : V => v = trkX2_rootOf F v)
    have h' : R.card + (trkX2_nonrootFinset F).card = Fintype.card V := by
      simpa [trkX2_nonrootFinset, R, Finset.card_univ, ne_eq] using h
    omega
  have hR : R.card = Nat.card F.ConnectedComponent := trkX2_rootset_card F
  have hac := hF.ncard_edgeSet_add_card_connectedComponent
  have hcardV : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  have hedge : F.edgeSet.ncard = F.edgeFinset.card := by
    rw [Set.ncard_eq_toFinset_card]
    congr 1
    ext e
    simp
  omega

/-- Key ordering the non-root vertices by decreasing depth from their component root. -/
noncomputable def trkX2_forestKey {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) (v : V) : ℕ :=
  trkX2_depth F v * (Fintype.card V + 1) + (Fintype.equivFin V v : ℕ)

lemma trkX2_forestKey_injective {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) : Function.Injective (trkX2_forestKey F) := by
  classical
  intro v w h
  let n : ℕ := Fintype.card V
  let efin : V ≃ Fin n := Fintype.equivFin V
  have hdiv_apply : ∀ u : V, trkX2_forestKey F u / (n + 1) = trkX2_depth F u := by
    intro u
    simp only [trkX2_forestKey, n, efin]
    rw [Nat.mul_comm (trkX2_depth F u) (Fintype.card V + 1),
      Nat.mul_add_div (Nat.succ_pos (Fintype.card V)),
      Nat.div_eq_of_lt (by simpa using (Fintype.equivFin V u).isLt),
      add_zero]
  have hdv : trkX2_depth F v = trkX2_depth F w := by
    have hdiv := congrArg (fun x : ℕ => x / (n + 1)) h
    rw [hdiv_apply v, hdiv_apply w] at hdiv
    exact hdiv
  have hev : (Fintype.equivFin V v : ℕ) = (Fintype.equivFin V w : ℕ) := by
    have hkey := h
    simp only [trkX2_forestKey] at hkey
    rw [hdv] at hkey
    exact Nat.add_left_cancel hkey
  exact (Fintype.equivFin V).injective (Fin.ext hev)

lemma trkX2_forestKey_lt_of_depth_lt {V : Type*} [Fintype V] [DecidableEq V]
    {F : SimpleGraph V} {v w : V} (h : trkX2_depth F v < trkX2_depth F w) :
    trkX2_forestKey F v < trkX2_forestKey F w := by
  let n : ℕ := Fintype.card V
  have h1 : trkX2_depth F v + 1 ≤ trkX2_depth F w := Nat.succ_le_of_lt h
  have h2 : (trkX2_depth F v + 1) * (n + 1) ≤ trkX2_depth F w * (n + 1) :=
    Nat.mul_le_mul_right (n + 1) h1
  have h3 : (Fintype.equivFin V v : ℕ) < n + 1 := by
    apply Nat.lt_succ_of_lt
    simpa [n] using (Fintype.equivFin V v).isLt
  calc trkX2_forestKey F v
      = trkX2_depth F v * (n + 1) + (Fintype.equivFin V v : ℕ) := by
          simp only [trkX2_forestKey, n]
    _ < trkX2_depth F v * (n + 1) + (n + 1) := Nat.add_lt_add_left h3 _
    _ = (trkX2_depth F v + 1) * (n + 1) := by ring
    _ ≤ trkX2_depth F w * (n + 1) := h2
    _ ≤ trkX2_depth F w * (n + 1) + (Fintype.equivFin V w : ℕ) := Nat.le_add_right _ _
    _ = trkX2_forestKey F w := by simp only [trkX2_forestKey, n]

/-- The linear order on vertices attached to a graph `F`: increasing `trkX2_forestKey`. -/
noncomputable def trkX2_forestLinearOrder {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) : LinearOrder V :=
  LinearOrder.lift' (trkX2_forestKey F) (trkX2_forestKey_injective F)

/-- Every finite forest admits a deterministic leaf-removal ordering of its edges. -/
noncomputable def trkX2_forestLeafEncoding {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) : trkX2_OrientedForest V := by
  classical
  letI : LinearOrder V := trkX2_forestLinearOrder F
  let s : Finset V := trkX2_nonrootFinset F
  let emb : Fin s.card ↪o V := s.orderEmbOfFin rfl
  refine ⟨s.card, fun t => emb (Fin.rev t),
    fun t => trkX2_parent F (emb (Fin.rev t)), ?_, ?_⟩
  · intro a b h
    exact Fin.rev_injective (emb.injective h)
  · intro t a hle hpeq
    let u : V := emb (Fin.rev t)
    let v : V := emb (Fin.rev a)
    have hu_mem : u ∈ s := s.orderEmbOfFin_mem rfl (Fin.rev t)
    have hu_ne : u ≠ trkX2_rootOf F u := (Finset.mem_filter.mp hu_mem).2
    have hdepth : trkX2_depth F v + 1 = trkX2_depth F u := by
      have hp := trkX2_depth_parent (F := F) (v := u) hu_ne
      have hpeq' : trkX2_parent F u = v := hpeq
      rw [hpeq'] at hp
      exact hp
    have hlt : trkX2_depth F v < trkX2_depth F u := by omega
    have hkey := trkX2_forestKey_lt_of_depth_lt hlt
    have hemb_lt : emb (Fin.rev a) < emb (Fin.rev t) := by
      change trkX2_forestKey F (emb (Fin.rev a)) < trkX2_forestKey F (emb (Fin.rev t))
      simpa [v, u] using hkey
    have hrev : Fin.rev a < Fin.rev t := (emb.lt_iff_lt).mp hemb_lt
    have hgt : t < a := (Fin.rev_lt_rev).mp hrev
    omega

lemma trkX2_forestLeafEncoding_adj {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) (t : Fin (trkX2_forestLeafEncoding F).m) :
    F.Adj ((trkX2_forestLeafEncoding F).l t) ((trkX2_forestLeafEncoding F).p t) := by
  classical
  letI : LinearOrder V := trkX2_forestLinearOrder F
  unfold trkX2_forestLeafEncoding
  dsimp only
  set s := trkX2_nonrootFinset F
  set emb : Fin s.card ↪o V := s.orderEmbOfFin rfl
  have hu_mem : emb (Fin.rev t) ∈ s := s.orderEmbOfFin_mem rfl (Fin.rev t)
  have hu_ne : emb (Fin.rev t) ≠ trkX2_rootOf F (emb (Fin.rev t)) :=
    (Finset.mem_filter.mp hu_mem).2
  exact trkX2_parent_adj hu_ne

lemma trkX2_forestLeafEncoding_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) (hF : F.IsAcyclic) :
    (trkX2_forestLeafEncoding F).edgeFinset = F.edgeFinset := by
  classical
  let e : trkX2_OrientedForest V := trkX2_forestLeafEncoding F
  have hsub : e.edgeFinset ⊆ F.edgeFinset := by
    intro z hz
    rw [trkX2_OrientedForest.edgeFinset, Finset.mem_image] at hz
    obtain ⟨t, -, rfl⟩ := hz
    rw [trkX2_OrientedForest.edgeMap]
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact trkX2_forestLeafEncoding_adj F t
  have hcard : F.edgeFinset.card ≤ e.edgeFinset.card := by
    rw [trkX2_OrientedForest.edgeFinset_card]
    have hm : e.m = (trkX2_nonrootFinset F).card := rfl
    rw [hm, trkX2_nonrootFinset_card F hF]
  exact Finset.eq_of_subset_of_card_le hsub hcard

/-- Weight of an unordered edge of `Fin N` given by the close-pair majorant. -/
noncomputable def trkX2_edgeWeight {V : Type*} (c : ℝ) (N : ℕ) (X : V → Pos) :
    Sym2 V → ℝ≥0∞ :=
  Sym2.lift ⟨fun i j => trkX2_wpos c N (X i) (X j),
    fun i j => trkX2_wpos_symm c N (X i) (X j)⟩

@[simp] lemma trkX2_edgeWeight_mk {V : Type*} (c : ℝ) (N : ℕ) (X : V → Pos) (i j : V) :
    trkX2_edgeWeight c N X s(i, j) = trkX2_wpos c N (X i) (X j) := rfl

lemma trkX2_edgeWeight_le_one {V : Type*} (c : ℝ) (N : ℕ) (X : V → Pos)
    (z : Sym2 V) : trkX2_edgeWeight c N X z ≤ 1 := by
  induction z using Sym2.ind with
  | _ i j => rw [trkX2_edgeWeight_mk]; exact trkX2_wpos_le_one c N (X i) (X j)

/-- The product along the leaf-removal list of a forest is the product of the edge
weights over its unordered edge set. -/
lemma trkX2_prod_leaf_eq_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) (hF : F.IsAcyclic) (c : ℝ) (N : ℕ) (X : V → Pos) :
    (∏ t : Fin (trkX2_forestLeafEncoding F).m,
        trkX2_wpos c N (X ((trkX2_forestLeafEncoding F).l t))
          (X ((trkX2_forestLeafEncoding F).p t)))
      = ∏ z ∈ F.edgeFinset, trkX2_edgeWeight c N X z := by
  classical
  let e := trkX2_forestLeafEncoding F
  have h1 : (∏ t : Fin e.m,
        trkX2_wpos c N (X (e.l t)) (X (e.p t)))
      = ∏ z ∈ e.edgeFinset, trkX2_edgeWeight c N X z := by
    rw [trkX2_OrientedForest.edgeFinset]
    rw [Finset.prod_image (s := (Finset.univ : Finset (Fin e.m)))
      (f := trkX2_edgeWeight c N X) (g := e.edgeMap)
      (fun x _ y _ h => e.edgeMap_injective h)]
    apply Finset.prod_congr rfl
    intro t _
    rw [trkX2_OrientedForest.edgeMap, trkX2_edgeWeight_mk]
  rw [h1, trkX2_forestLeafEncoding_edgeFinset F hF]

/-- Direct product-to-leaf-integration connection: any leaf-removal encoding integrates
to at most `β ^ m` under a probability measure with leaf bound `β`. -/
lemma trkX2_orientedForest_integral_le {V : Type*} [Fintype V] [DecidableEq V]
    {μ : Measure Phase} [IsProbabilityMeasure μ]
    {c : ℝ} {N : ℕ} {β : ℝ≥0∞}
    (hleaf : ∀ y : Pos, ∫⁻ z : Phase, trkX2_wpos c N z.1 y ∂μ ≤ β)
    (e : trkX2_OrientedForest V) :
    ∫⁻ X : V → Phase,
        ∏ t : Fin e.m, trkX2_wpos c N (X (e.l t)).1 (X (e.p t)).1
        ∂(Measure.pi fun _ : V => μ)
      ≤ β ^ e.m :=
  trkX2_forest_integral_le (ι := V) (μ := μ) (c := c) (N := N) (β := β)
    hleaf e.m e.l e.p e.linj e.parent_ok

/-- The no-isolated-vertex counting inequality: a finite graph has at most twice as many
support vertices as edges. -/
lemma trkX2_support_card_le_two_mul_edges {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) :
    F.support.toFinset.card ≤ 2 * F.edgeFinset.card := by
  classical
  rw [← SimpleGraph.sum_degrees_support_eq_twice_card_edges F]
  calc F.support.toFinset.card
      = ∑ _v ∈ F.support.toFinset, (1 : ℕ) := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ ∑ v ∈ F.support.toFinset, F.degree v := by
        apply Finset.sum_le_sum
        intro v hv
        have hpos : 0 < F.degree v :=
          (SimpleGraph.degree_pos_iff_mem_support F v).mpr (Set.mem_toFinset.mp hv)
        omega

end VPFPChaos.Tracking.X2
