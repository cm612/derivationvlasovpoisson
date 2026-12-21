module

public import CoulombCutoff.Long.S5Paths.FarImpulseGeomAux

@[expose] public section

namespace CoulombCutoff

/-- A smaller threshold only deletes edges. -/
theorem pathsBootstrap_graph_mono {N : ℕ} (Z : Config N) {r R : ℝ} (h : r ≤ R) :
    initialGraph Z r ≤ initialGraph Z R := by
  intro i j hij
  obtain ⟨hne, ha | ha⟩ := hij
  · exact ⟨hne, Or.inl (ha.trans h)⟩
  · exact ⟨hne, Or.inr (ha.trans h)⟩

/-- A walk concatenates phase-space displacements, each at most the graph threshold. -/
theorem pathsBootstrap_walk_dist {N : ℕ} (Z : Config N) (r : ℝ) {i j : Fin N}
    (p : (initialGraph Z r).Walk i j) :
    phaseDist (Z i) (Z j) ≤ (p.length : ℝ) * r := by
  induction p with
  | nil => simp [phaseDist]
  | @cons u v w huv p ih =>
    have hd : phaseDist (Z u) (Z v) ≤ r := by
      rcases huv.2 with h | h
      · exact h
      · rw [multAux_dist_comm]; exact h
    have ht := multAux_dist_triangle (Z u) (Z v) (Z w)
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith only [ht, hd, ih]

/-- A small group is inside its original graph component and has diameter bounded by
the size of that component times the smaller threshold. -/
theorem pathsBootstrap_group_dist {N m : ℕ} (Z : Config N) {r R : ℝ}
    (hr : 0 ≤ r) (hR : r ≤ R) {i j : Fin N}
    (hc : ((initialGraph Z R).connectedComponentMk i).supp.ncard ≤ m)
    (hreach : (initialGraph Z r).Reachable i j) :
    phaseDist (Z i) (Z j) ≤ (m : ℝ) * r := by
  classical
  let G := initialGraph Z r
  let H := initialGraph Z R
  let p : G.Path i j := hreach.some.toPath
  let w : G.Walk i j := p
  let S := (H.connectedComponentMk i).supp
  have hsub : (↑w.support.toFinset : Set (Fin N)) ⊆ S := by
    intro k hk
    have hm : k ∈ w.support := by simpa using hk
    have hh := (SimpleGraph.Walk.reachable_of_mem_support hm w.start_mem_support).mono
      (pathsBootstrap_graph_mono Z hR)
    exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr (SimpleGraph.ConnectedComponent.sound hh)
  have hc' := Set.ncard_le_ncard hsub (Set.toFinite S)
  rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup p.prop.support_nodup,
    SimpleGraph.Walk.length_support] at hc'
  have hn : w.length ≤ m := (Nat.le_succ _).trans (hc'.trans hc)
  exact (pathsBootstrap_walk_dist Z r w).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hr)

/-- The labels of a small group form a nonempty finset with the component-size bound. -/
theorem pathsBootstrap_group_labels {N m : ℕ} (Z : Config N) {r R : ℝ} (hR : r ≤ R)
    (i : Fin N) (hc : ((initialGraph Z R).connectedComponentMk i).supp.ncard ≤ m) :
    let A := (Set.toFinite ((initialGraph Z r).connectedComponentMk i).supp).toFinset
    i ∈ A ∧ A.card ≤ m ∧ ∀ j ∈ A, (initialGraph Z r).Reachable i j := by
  classical
  let G := initialGraph Z r
  let H := initialGraph Z R
  let A := (Set.toFinite (G.connectedComponentMk i).supp).toFinset
  change i ∈ A ∧ A.card ≤ m ∧ _
  have hA : (↑A : Set (Fin N)) ⊆ (H.connectedComponentMk i).supp := by
    intro j hj
    have hj' : j ∈ (G.connectedComponentMk i).supp := by simpa [A] using hj
    exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
      (SimpleGraph.ConnectedComponent.sound
        ((SimpleGraph.ConnectedComponent.exact
          ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hj')).mono (pathsBootstrap_graph_mono Z hR)))
  have hh := Set.ncard_le_ncard hA (Set.toFinite (H.connectedComponentMk i).supp)
  rw [Set.ncard_coe_finset] at hh
  refine ⟨by simp [A, SimpleGraph.ConnectedComponent.mem_supp_iff], hh.trans hc, ?_⟩
  intro j hj
  have hm : j ∈ (G.connectedComponentMk i).supp := by simpa [A] using hj
  exact (SimpleGraph.ConnectedComponent.exact
    ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hm)).symm

end CoulombCutoff
