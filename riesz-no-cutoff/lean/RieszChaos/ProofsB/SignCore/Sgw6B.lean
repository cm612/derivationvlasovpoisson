module

public import RieszChaos.ProofsB.SignCore.SgwDefs

/-! # Graph lemmas for the forest bound G6 (prefix `sgw6`). -/

@[expose] public section
open Finset
open scoped Classical

namespace RieszChaos.ProofsB

/-- An acyclic set of edges inside `G` with the same reachability as `G`. -/
theorem sgw6_exists_forest {V : Type*} (G : Finset (Sym2 V)) :
    ∃ T ⊆ G, (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).IsAcyclic ∧
      ∀ a b : V, SgwJoin T a b ↔ SgwJoin G a b := by
  obtain ⟨H, hHle, hHac, hHreach⟩ :=
    (SimpleGraph.fromEdgeSet (G : Set (Sym2 V))).exists_isAcyclic_reachable_eq_le
  refine ⟨G.filter (fun e => e ∈ H.edgeSet), Finset.filter_subset _ _, ?_⟩
  have hfe : SimpleGraph.fromEdgeSet ((G.filter (fun e => e ∈ H.edgeSet) : Finset (Sym2 V)) :
      Set (Sym2 V)) = H := by
    ext v w
    rw [SimpleGraph.fromEdgeSet_adj]
    constructor
    · rintro ⟨hmem, -⟩
      have h1 := Finset.mem_filter.1 (Finset.mem_coe.1 hmem)
      exact (SimpleGraph.mem_edgeSet H).1 h1.2
    · intro hadj
      have hG := hHle hadj
      rw [SimpleGraph.fromEdgeSet_adj] at hG
      exact ⟨Finset.mem_coe.2 (Finset.mem_filter.2
        ⟨Finset.mem_coe.1 hG.1, (SimpleGraph.mem_edgeSet H).2 hadj⟩), H.ne_of_adj hadj⟩
  refine ⟨?_, fun a b => ?_⟩
  · rw [hfe]; exact hHac
  · unfold SgwJoin
    rw [hfe]
    exact Eq.to_iff (congrFun (congrFun hHreach a) b)

/-- Multiplying by weights in `[0,1]` decreases the product when the set shrinks. -/
theorem sgw6_prod_le_of_subset {V : Type*} [DecidableEq V] {ω : Sym2 V → ℝ}
    (h : ∀ e, 0 ≤ ω e ∧ ω e ≤ 1) {T G : Finset (Sym2 V)} (hTG : T ⊆ G) :
    ∏ e ∈ G, ω e ≤ ∏ e ∈ T, ω e := by
  have hsd : (∏ e ∈ G \ T, ω e) * ∏ e ∈ T, ω e = ∏ e ∈ G, ω e := Finset.prod_sdiff hTG
  have h1 : ∏ e ∈ G \ T, ω e ≤ 1 := Finset.prod_le_one₀ (fun e _ => (h e).1) (fun e _ => (h e).2)
  have h2 : 0 ≤ ∏ e ∈ T, ω e := Finset.prod_nonneg fun e _ => (h e).1
  rw [← hsd]
  exact mul_le_of_le_one_left h2 h1

theorem sgw6_join_symm {V : Type*} {G : Finset (Sym2 V)} {a b : V} (h : SgwJoin G a b) :
    SgwJoin G b a := by
  unfold SgwJoin at *
  exact h.symm

/-- A star of an edge has at most two points. -/
theorem sgw6_card_star {V : Type*} [Fintype V] (e : Sym2 V) :
    (Finset.univ.filter fun v : V => v ∈ e).card ≤ 2 := by
  induction e using Sym2.ind with
  | mk a b =>
    refine (Finset.card_le_card (t := {a, b}) ?_).trans Finset.card_le_two
    intro v hv
    have hv' := (Finset.mem_filter.1 hv).2
    rw [Sym2.mem_iff] at hv'
    rcases hv' with rfl | rfl <;> simp

/-- The points of a set of edges, at most twice its size. -/
theorem sgw6_card_verts {V : Type*} [Fintype V] (T : Finset (Sym2 V)) :
    (sgwVerts T).card ≤ 2 * T.card := by
  have hsub : sgwVerts T ⊆ T.biUnion fun e => Finset.univ.filter fun v : V => v ∈ e := by
    intro v hv
    obtain ⟨-, e, he, hve⟩ := Finset.mem_filter.1 hv
    exact Finset.mem_biUnion.2 ⟨e, he, Finset.mem_filter.2 ⟨Finset.mem_univ _, hve⟩⟩
  calc (sgwVerts T).card ≤ (T.biUnion fun e => Finset.univ.filter fun v : V => v ∈ e).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ e ∈ T, (Finset.univ.filter fun v : V => v ∈ e).card := Finset.card_biUnion_le
    _ ≤ ∑ e ∈ T, 2 := Finset.sum_le_sum fun e _ => sgw6_card_star e
    _ = 2 * T.card := by rw [Finset.sum_const, smul_eq_mul]; ring

/-- A vertex joined to another one by edges of `T` is a point of `T`. -/
theorem sgw6_vert_of_join {V : Type*} [Fintype V] {T : Finset (Sym2 V)} {a b : V}
    (hab : a ≠ b) (h : SgwJoin T a b) : a ∈ sgwVerts T := by
  unfold SgwJoin at h
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  rcases h.cases_head with h' | ⟨c, hac, -⟩
  · exact absurd h' hab
  · rw [SimpleGraph.fromEdgeSet_adj] at hac
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, s(a, c), Finset.mem_coe.1 hac.1,
      Sym2.mem_mk_left a c⟩

/-- The pairs of points of `T`: every edge joining two points of `T` lies here. -/
noncomputable def sgw6S {V : Type*} [Fintype V] (T : Finset (Sym2 V)) : Finset (Sym2 V) :=
  ((sgwVerts T) ×ˢ (sgwVerts T)).image fun p => s(p.1, p.2)

theorem sgw6_card_S {V : Type*} [Fintype V] (T : Finset (Sym2 V)) :
    (sgw6S T).card ≤ (2 * T.card) ^ 2 := by
  unfold sgw6S
  calc _ ≤ ((sgwVerts T) ×ˢ (sgwVerts T)).card := Finset.card_image_le
    _ = (sgwVerts T).card * (sgwVerts T).card := Finset.card_product _ _
    _ ≤ (2 * T.card) * (2 * T.card) :=
        Nat.mul_le_mul (sgw6_card_verts T) (sgw6_card_verts T)
    _ = (2 * T.card) ^ 2 := by ring

/-- An edge of `G` lies in `sgw6S T` when `T` joins the same points as `G`. -/
theorem sgw6_edge_mem_S {V : Type*} [Fintype V] {T G : Finset (Sym2 V)}
    (hspec : ∀ a b : V, SgwJoin T a b ↔ SgwJoin G a b) {e : Sym2 V} (he : e ∈ G)
    (hd : ¬ e.IsDiag) : e ∈ sgw6S T := by
  induction e using Sym2.ind with
  | mk a b =>
    have hab : a ≠ b := fun h => hd (Sym2.mk_isDiag_iff.2 h)
    have hJ : SgwJoin G a b :=
      SimpleGraph.Adj.reachable ((SimpleGraph.fromEdgeSet_adj _).2 ⟨Finset.mem_coe.2 he, hab⟩)
    have hT : SgwJoin T a b := (hspec a b).2 hJ
    unfold sgw6S
    exact Finset.mem_image.2 ⟨(a, b), Finset.mem_product.2
      ⟨sgw6_vert_of_join hab hT, sgw6_vert_of_join (Ne.symm hab) (sgw6_join_symm hT)⟩, rfl⟩

end RieszChaos.ProofsB
