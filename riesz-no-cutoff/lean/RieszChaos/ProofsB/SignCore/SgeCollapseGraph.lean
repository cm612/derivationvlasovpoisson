module

public import RieszChaos.ProofsB.SignCore.SgwBasic

/-! # Contract a connected edge set and discard loops -/
@[expose] public section

open Finset SimpleGraph

namespace RieszChaos.ProofsB

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Map the edges through the quotient and retain only non-loop images. -/
noncomputable def sgeCollapseGraph (π : V → W) (G : Finset (Sym2 V)) : Finset (Sym2 W) :=
  (G.image (Sym2.map π)).filter fun e => ¬e.IsDiag

theorem sge_collapse_card (π : V → W) (G : Finset (Sym2 V)) :
    (sgeCollapseGraph π G).card ≤ G.card :=
  (Finset.card_filter_le _ _).trans Finset.card_image_le

theorem sge_collapse_join (π : V → W) {G : Finset (Sym2 V)} {a b : V}
    (h : SgwJoin G a b) : SgwJoin (sgeCollapseGraph π G) (π a) (π b) := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hab w ih =>
      by_cases heq : π a = π b
      · rw [heq]
        exact ih
      · refine (sgwJoin_edge ?_).trans ih
        have he := (SimpleGraph.fromEdgeSet_adj _).1 hab
        exact Finset.mem_filter.2
          ⟨mem_image.2 ⟨s(a,b), he.1, Sym2.map_mk π a b⟩, fun h => heq (Sym2.mk_isDiag_iff.1 h)⟩

theorem sge_collapse_verts_subset (π : V → W) (G : Finset (Sym2 V)) :
    sgwVerts (sgeCollapseGraph π G) ⊆ (sgwVerts G).image π := by
  intro a ha
  obtain ⟨e, he, hae⟩ := sgw_mem_verts.1 ha
  obtain ⟨f, hf, rfl⟩ := mem_image.1 (mem_filter.1 he).1
  obtain ⟨v, hv, rfl⟩ := Sym2.mem_map.1 hae
  exact mem_image.2 ⟨v, sgw_mem_verts.2 ⟨f, hf, hv⟩, rfl⟩

theorem sge_collapse_conn (π : V → W) {G : Finset (Sym2 V)} (hG : SgwConn G) :
    SgwConn (sgeCollapseGraph π G) := by
  refine ⟨fun _ he => (mem_filter.1 he).2, fun a ha b hb => ?_⟩
  obtain ⟨i, hi, rfl⟩ := mem_image.1 (sge_collapse_verts_subset π G ha)
  obtain ⟨j, hj, rfl⟩ := mem_image.1 (sge_collapse_verts_subset π G hb)
  exact sge_collapse_join π (hG.2 i hi j hj)

theorem sge_join_mem_verts {G : Finset (Sym2 V)} {i j : V} (hne : i ≠ j) (h : SgwJoin G i j) :
    i ∈ sgwVerts G := by
  obtain ⟨w⟩ := h
  cases w with
  | nil => exact (hne rfl).elim
  | @cons a b c hab v =>
      exact sgw_mem_verts.2 ⟨s(i,b), (SimpleGraph.fromEdgeSet_adj _).1 hab |>.1, by simp⟩

/-- No image vertex is lost when the connected image has two distinct
vertices. This also bounds the number of possible original supports. -/
theorem sge_collapse_support (π : V → W) {G : Finset (Sym2 V)} (hG : SgwConn G)
    {a b : V} (ha : a ∈ sgwVerts G) (hb : b ∈ sgwVerts G) (hne : π a ≠ π b) :
    (sgwVerts G).image π = sgwVerts (sgeCollapseGraph π G) := by
  refine Subset.antisymm ?_ (sge_collapse_verts_subset π G)
  intro w hw
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hw
  by_cases h : π i = π a
  · exact sge_join_mem_verts (by simpa only [h] using hne)
      (sge_collapse_join π (hG.2 i hi b hb))
  · exact sge_join_mem_verts h (sge_collapse_join π (hG.2 i hi a ha))

#print axioms sge_collapse_card
#print axioms sge_collapse_join
#print axioms sge_collapse_verts_subset
#print axioms sge_collapse_conn
#print axioms sge_join_mem_verts
#print axioms sge_collapse_support

end RieszChaos.ProofsB
