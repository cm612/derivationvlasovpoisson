module

public import RieszChaos.ProofsB.SignCore.SgwDefs

/-! # Distances in acyclic graphs (prefix `sgt1`). -/

@[expose] public section
open scoped Classical
namespace RieszChaos.ProofsB

/-- Adjacent vertices of an acyclic graph have distances to a common root differing by one. -/
theorem sgt1_dist_adj {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic) {a b r : V}
    (hab : G.Adj a b) (hr : G.Reachable a r) :
    G.dist a r = G.dist b r + 1 ∨ G.dist b r = G.dist a r + 1 := by
  obtain ⟨Pa, hPa, hlPa⟩ := hr.exists_path_of_dist
  have hbr : G.Reachable b r := hab.symm.reachable.trans hr
  obtain ⟨Pb, hPb, hlPb⟩ := hbr.exists_path_of_dist
  by_cases ha : a ∈ Pb.support
  · have hlt := Pb.length_dropUntil_lt_length ha hab.ne
    have h1 := SimpleGraph.dist_le (Pb.dropUntil a ha)
    have h2 := SimpleGraph.dist_le (SimpleGraph.Walk.cons hab.symm Pa)
    simp only [SimpleGraph.Walk.length_cons] at h2
    right
    omega
  · have hc : (SimpleGraph.Walk.cons hab Pb).IsPath :=
      (SimpleGraph.Walk.cons_isPath_iff _ _).2 ⟨hPb, ha⟩
    have heq := hG.path_unique (⟨SimpleGraph.Walk.cons hab Pb, hc⟩ : G.Path a r)
      (⟨Pa, hPa⟩ : G.Path a r)
    have hl := congrArg (fun p : G.Walk a r => p.length) (congrArg Subtype.val heq)
    simp only [SimpleGraph.Walk.length_cons] at hl
    left
    omega

/-- Two neighbours of `a` closer to the root by one coincide. -/
theorem sgt1_unique {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic) {a b w r : V}
    (hab : G.Adj a b) (haw : G.Adj a w) (hr : G.Reachable a r)
    (hb : G.dist b r + 1 = G.dist a r) (hw : G.dist w r + 1 = G.dist a r) : b = w := by
  obtain ⟨Pb, hPb, hlPb⟩ := (hab.symm.reachable.trans hr).exists_path_of_dist
  obtain ⟨Pw, hPw, hlPw⟩ := (haw.symm.reachable.trans hr).exists_path_of_dist
  have hnb : a ∉ Pb.support := fun h => by
    have h1 := SimpleGraph.dist_le (Pb.dropUntil a h)
    have h2 := Pb.length_dropUntil_le_length h
    omega
  have hnw : a ∉ Pw.support := fun h => by
    have h1 := SimpleGraph.dist_le (Pw.dropUntil a h)
    have h2 := Pw.length_dropUntil_le_length h
    omega
  have hc1 : (SimpleGraph.Walk.cons hab Pb).IsPath :=
    (SimpleGraph.Walk.cons_isPath_iff _ _).2 ⟨hPb, hnb⟩
  have hc2 : (SimpleGraph.Walk.cons haw Pw).IsPath :=
    (SimpleGraph.Walk.cons_isPath_iff _ _).2 ⟨hPw, hnw⟩
  have heq := hG.path_unique (⟨SimpleGraph.Walk.cons hab Pb, hc1⟩ : G.Path a r)
    (⟨SimpleGraph.Walk.cons haw Pw, hc2⟩ : G.Path a r)
  have hv := congrArg (fun p : G.Walk a r => p.getVert 1) (congrArg Subtype.val heq)
  simpa using hv

/-- A vertex not equal to the root has a neighbour one step closer to it. -/
theorem sgt1_step {V : Type*} {G : SimpleGraph V} {v r : V} (hr : G.Reachable v r) (hne : v ≠ r) :
    ∃ w, G.Adj v w ∧ G.dist w r + 1 = G.dist v r := by
  obtain ⟨P, -, hl⟩ := hr.exists_path_of_dist
  cases P with
  | nil => exact absurd rfl hne
  | cons h q =>
    refine ⟨_, h, ?_⟩
    simp only [SimpleGraph.Walk.length_cons] at hl
    have h1 := SimpleGraph.dist_le q
    obtain ⟨Q, -, hQ⟩ := q.reachable.exists_path_of_dist
    have h2 := SimpleGraph.dist_le (SimpleGraph.Walk.cons h Q)
    simp only [SimpleGraph.Walk.length_cons] at h2
    omega

/-- A path in a graph whose edges lie in a finset `T` has length at most `T.card`. -/
theorem sgt1_path_card {V : Type*} {T : Finset (Sym2 V)}
    {u v : V} (P : (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).Walk u v) (hP : P.IsPath) :
    P.length ≤ T.card := by
  have hnd := hP.isTrail.edges_nodup
  have hsub : P.edges.toFinset ⊆ T := by
    intro e he
    rw [List.mem_toFinset] at he
    have h := P.edges_subset_edgeSet he
    rw [SimpleGraph.edgeSet_fromEdgeSet] at h
    exact Finset.mem_coe.1 h.1
  calc P.length = P.edges.length := (P.length_edges).symm
    _ = P.edges.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ T.card := Finset.card_le_card hsub

end RieszChaos.ProofsB
