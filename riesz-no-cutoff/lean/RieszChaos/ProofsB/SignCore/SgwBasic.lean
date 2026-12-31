module

public import RieszChaos.ProofsB.SignCore.SgwDefs

/-! # Common lemmas for the concrete weights (finite combinatorics). -/

@[expose] public section
namespace RieszChaos.ProofsB
open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem sgw_mem_verts {G : Finset (Sym2 V)} {v : V} : v ∈ sgwVerts G ↔ ∃ e ∈ G, v ∈ e := by
  unfold sgwVerts; simp

theorem sgwVerts_mono {G G' : Finset (Sym2 V)} (h : G ⊆ G') : sgwVerts G ⊆ sgwVerts G' := by
  intro v hv
  obtain ⟨e, he, hv⟩ := sgw_mem_verts.1 hv
  exact sgw_mem_verts.2 ⟨e, h he, hv⟩

theorem sgw_mem_verts_insert (e : Sym2 V) (G : Finset (Sym2 V)) (v : V) :
    v ∈ sgwVerts (insert e G) ↔ v ∈ sgwVerts G ∨ v ∈ e := by
  rw [sgw_mem_verts, sgw_mem_verts]
  constructor
  · rintro ⟨f, hf, hv⟩
    rcases Finset.mem_insert.1 hf with rfl | hf
    · exact Or.inr hv
    · exact Or.inl ⟨f, hf, hv⟩
  · rintro (⟨f, hf, hv⟩ | hv)
    · exact ⟨f, Finset.mem_insert_of_mem hf, hv⟩
    · exact ⟨e, Finset.mem_insert_self _ _, hv⟩

theorem sgwJoin_mono {G G' : Finset (Sym2 V)} (h : G ⊆ G') {a b : V} (hj : SgwJoin G a b) :
    SgwJoin G' a b :=
  hj.mono (SimpleGraph.fromEdgeSet_mono (Finset.coe_subset.2 h))

theorem sgwJoin_trans {G : Finset (Sym2 V)} {a b c : V} (h1 : SgwJoin G a b)
    (h2 : SgwJoin G b c) : SgwJoin G a c :=
  h1.trans h2

theorem sgwJoin_symm {G : Finset (Sym2 V)} {a b : V} (h : SgwJoin G a b) : SgwJoin G b a :=
  h.symm

theorem sgwJoin_edge {G : Finset (Sym2 V)} {x y : V} (he : s(x, y) ∈ G) : SgwJoin G x y := by
  by_cases hxy : x = y
  · subst hxy; exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromEdgeSet_adj _).2
      ⟨Finset.mem_coe.2 he, hxy⟩)

/-- Vertices reached from a closed set are in the set. -/
theorem sgw_walk_closed (H : SimpleGraph V) (T : Set V)
    (hcl : ∀ z w, H.Adj z w → z ∈ T → w ∈ T) : ∀ {x y : V}, H.Walk x y → x ∈ T → y ∈ T
  | _, _, .nil, hx => hx
  | _, _, .cons h p, hx => sgw_walk_closed H T hcl p (hcl _ _ h hx)

theorem sgw_conn_of_root {G : Finset (Sym2 V)} (hd : ∀ e ∈ G, ¬ e.IsDiag) {c : V}
    (hr : ∀ z ∈ sgwVerts G, SgwJoin G c z) : SgwConn G :=
  ⟨hd, fun a ha b hb => (hr a ha).symm.trans (hr b hb)⟩

theorem sgw_conn_insert {G : Finset (Sym2 V)} (hG : SgwConn G) {p q : V} (hpq : p ≠ q)
    (hq : q ∈ sgwVerts G) : SgwConn (insert s(p, q) G) := by
  refine sgw_conn_of_root (c := q) ?_ ?_
  · intro e he
    rcases Finset.mem_insert.1 he with rfl | he
    · exact fun h => hpq (Sym2.mk_isDiag_iff.1 h)
    · exact hG.1 e he
  · intro z hz
    rcases (sgw_mem_verts_insert _ _ _).1 hz with hz | hz
    · exact sgwJoin_mono (Finset.subset_insert _ _) (hG.2 q hq z hz)
    · rcases Sym2.mem_iff.1 hz with h | h
      · subst h
        exact sgwJoin_symm (sgwJoin_edge (Finset.mem_insert_self _ _))
      · subst h
        exact SimpleGraph.Reachable.refl _

theorem sgw_mem_verts_union {G₁ G₂ : Finset (Sym2 V)} {v : V} (hv : v ∈ sgwVerts (G₁ ∪ G₂)) :
    v ∈ sgwVerts G₁ ∨ v ∈ sgwVerts G₂ := by
  obtain ⟨e, he, hv⟩ := sgw_mem_verts.1 hv
  rcases Finset.mem_union.1 he with he | he
  · exact Or.inl (sgw_mem_verts.2 ⟨e, he, hv⟩)
  · exact Or.inr (sgw_mem_verts.2 ⟨e, he, hv⟩)

theorem sgw_conn_union {G₁ G₂ : Finset (Sym2 V)} (h₁ : SgwConn G₁) (h₂ : SgwConn G₂)
    {c : V} (hc₁ : c ∈ sgwVerts G₁) (hc₂ : c ∈ sgwVerts G₂) : SgwConn (G₁ ∪ G₂) := by
  refine sgw_conn_of_root (c := c) ?_ ?_
  · intro e he
    rcases Finset.mem_union.1 he with he | he
    · exact h₁.1 e he
    · exact h₂.1 e he
  · intro z hz
    rcases sgw_mem_verts_union hz with hz | hz
    · exact sgwJoin_mono Finset.subset_union_left (h₁.2 c hc₁ z hz)
    · exact sgwJoin_mono Finset.subset_union_right (h₂.2 c hc₂ z hz)

theorem sgw_card_verts (G : Finset (Sym2 V)) : (sgwVerts G).card ≤ 2 * G.card := by
  have hsub : sgwVerts G ⊆ G.biUnion (fun e => Finset.univ.filter fun v => v ∈ e) := by
    intro v hv
    obtain ⟨e, he, hv⟩ := sgw_mem_verts.1 hv
    exact Finset.mem_biUnion.2 ⟨e, he, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩⟩
  have h2 : ∀ e : Sym2 V, (Finset.univ.filter fun v => v ∈ e).card ≤ 2 := by
    intro e
    induction e using Sym2.ind with
    | _ x y =>
      have hs : (Finset.univ.filter fun v => v ∈ s(x, y)) ⊆ {x, y} := by
        intro v hv
        rw [Finset.mem_filter] at hv
        rcases Sym2.mem_iff.1 hv.2 with h | h
        · simp [h]
        · simp [h]
      exact (Finset.card_le_card hs).trans Finset.card_le_two
  calc (sgwVerts G).card ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ e ∈ G, (Finset.univ.filter fun v => v ∈ e).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ G, 2 := Finset.sum_le_sum fun e _ => h2 e
    _ = 2 * G.card := by simp [mul_comm]

/-- Fibre bound: a sum over `s` of a function of the image is bounded by the fibre sizes. -/
theorem sgw_fibre {X Y : Type*} [DecidableEq Y] (s : Finset X) (t : Finset Y) (π : X → Y)
    (hmap : ∀ x ∈ s, π x ∈ t) (K : Y → ℕ) (hK : ∀ y ∈ t, (s.filter fun x => π x = y).card ≤ K y)
    (h : Y → ℝ) (hh : ∀ y, 0 ≤ h y) :
    ∑ x ∈ s, h (π x) ≤ ∑ y ∈ t, (K y : ℝ) * h y := by
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_le_sum fun y hy => ?_
  rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.1 hx).2])]
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hK y hy) (hh y)

/-! ### Sums over connected sets, `sgwAn` -/

theorem sgwAn_small {ω : Sym2 V → ℝ} {m : ℕ} {A : Finset V} (h : A.card ≤ 1) :
    sgwAn ω m A = 1 := by
  unfold sgwAn; rw [if_pos h]

open scoped Classical in
theorem sgwAn_big {ω : Sym2 V → ℝ} {m : ℕ} {A : Finset V} (h : 2 ≤ A.card) :
    sgwAn ω m A = ∑ G : Finset (Sym2 V),
      if G.card ≤ m ∧ SgwConn G ∧ A ⊆ sgwVerts G then ∏ e ∈ G, ω e else 0 := by
  unfold sgwAn; rw [if_neg (by omega)]; congr 1; funext G; congr

theorem sgwAn_nonneg {ω : Sym2 V → ℝ} (h0 : ∀ e, 0 ≤ ω e) (m : ℕ) (A : Finset V) :
    0 ≤ sgwAn ω m A := by
  by_cases h : A.card ≤ 1
  · rw [sgwAn_small h]; exact zero_le_one
  · rw [sgwAn_big (by omega)]
    exact Finset.sum_nonneg fun G _ => by
      split_ifs
      · exact Finset.prod_nonneg fun e _ => h0 e
      · exact le_refl _

theorem sgwAn_mono_edges {ω : Sym2 V → ℝ} (h0 : ∀ e, 0 ≤ ω e) {m n : ℕ} (hmn : m ≤ n)
    (A : Finset V) : sgwAn ω m A ≤ sgwAn ω n A := by
  by_cases h : A.card ≤ 1
  · rw [sgwAn_small h, sgwAn_small h]
  · rw [sgwAn_big (by omega), sgwAn_big (by omega)]
    refine Finset.sum_le_sum fun G _ => ?_
    split_ifs with h2 h3
    · exact le_refl _
    · exact absurd ⟨le_trans h2.1 hmn, h2.2⟩ h3
    · exact Finset.prod_nonneg fun e _ => h0 e
    · exact le_refl _

end RieszChaos.ProofsB
