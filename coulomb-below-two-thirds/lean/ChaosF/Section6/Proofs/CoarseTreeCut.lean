module
public import ChaosF.Section6.Proofs.CoarseTreeOmit
public import ChaosF.Section6.Proofs.CoarseGraphCut
public import ChaosF.Section3.Proofs.TreeEnum

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Classical
open scoped ENNReal

theorem coarseGraphComp_connected {N : ℕ} (G : SimpleGraph (Fin N)) (i : Fin N) :
    (G.induce (coarseGraphComp G i : Set (Fin N))).Connected := by
  have he : (coarseGraphComp G i : Set (Fin N)) = (G.connectedComponentMk i).supp := by
    ext j
    rw [Finset.mem_coe,coarseGraphComp_mem,SimpleGraph.ConnectedComponent.mem_supp_iff,
      SimpleGraph.ConnectedComponent.eq]
    exact ⟨SimpleGraph.Reachable.symm,SimpleGraph.Reachable.symm⟩
  rw [he]
  exact (SimpleGraph.ConnectedComponent.maximal_connected_induce_supp _).1

/-- If every injective connected ordered witness of size m+1 meets D,
the retained graph has no component larger than m. -/
theorem coarseTree_cut {α : Type*} {N m : ℕ} (E : α → α → Prop)
    (hE : ∀ x y, E x y ↔ E y x) (Z : Fin N → α) (D : Finset (Fin N))
    (hD : ∀ t : Fin (m+1) → Fin N, Function.Injective t →
      (fun j => Z (t j)) ∈ coarseTreeEvent E m → ∃ j, t j ∈ D) :
    ∀ i ∉ D, (coarseGraphComp (coarseGraphCut (SimpleGraph.fromRel fun i j => E (Z i) (Z j)) D) i).card ≤ m := by
  classical
  let G := SimpleGraph.fromRel fun i j => E (Z i) (Z j)
  let Q := coarseGraphCut G D
  have hAdj {i j : Fin N} (h : Q.Adj i j) : i ∉ D ∧ j ∉ D ∧ E (Z i) (Z j) := by
    change (coarseGraphCut G D).Adj i j at h
    rw [coarseGraphCut,SimpleGraph.fromRel_adj] at h
    have hh : i ∉ D ∧ j ∉ D ∧ G.Adj i j := by
      rcases h.2 with h'|h'
      · exact h'
      · exact ⟨h'.2.1,h'.1,h'.2.2.symm⟩
    refine ⟨hh.1,hh.2.1,?_⟩
    have he := hh.2.2
    change (SimpleGraph.fromRel fun i j => E (Z i) (Z j)).Adj i j at he
    rw [SimpleGraph.fromRel_adj] at he
    exact he.2.elim id (hE _ _).mpr
  have hret {i j : Fin N} (hi : i ∉ D) (h : Q.Reachable i j) : j ∉ D := by
    obtain ⟨w⟩ := h
    induction w with
    | nil => exact hi
    | cons h w ih => exact ih (hAdj h).2.1
  intro i hi
  change (coarseGraphComp Q i).card ≤ m
  by_contra! hbig
  let T := coarseGraphComp Q i
  have hT : m < T.card := hbig
  obtain ⟨f,hfT,hfinj,hfadj⟩ := te_order Q T (coarseGraphComp_connected Q i) i
    ((coarseGraphComp_mem Q i i).mpr SimpleGraph.Reachable.rfl) (m+1) (by omega) (by omega)
  let t : Fin (m+1) → Fin N := fun j => f j.val
  have ht : Function.Injective t := fun j k h => Fin.ext (hfinj _ j.isLt _ k.isLt h)
  have hpar (u : Fin m) : ∃ j < u.val+1, Q.Adj (f j) (f (u.val+1)) :=
    hfadj (u.val+1) (by omega) (by omega)
  choose p hp using hpar
  have hw : (fun j => Z (t j)) ∈ coarseTreeEvent E m := by
    refine ⟨fun u => ⟨p u,by have := (hp u).1; omega⟩,fun u => (hp u).1,fun u => ?_⟩
    exact (hAdj (hp u).2).2.2
  obtain ⟨j,hj⟩ := hD t ht hw
  exact hret hi ((coarseGraphComp_mem Q i (t j)).mp (hfT j.val j.isLt)) hj
end ChaosF.Proofs
