module
public import ChaosF.Section6.Proofs.CoarseClean

@[expose] public section
namespace ChaosF.Proofs
open Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false

noncomputable def coarseGraphComp {N : ℕ} (G : SimpleGraph (Fin N)) (i : Fin N) : Finset (Fin N) :=
  univ.filter fun j => G.Reachable i j

def coarseGraphCut {N : ℕ} (G : SimpleGraph (Fin N)) (D : Finset (Fin N)) : SimpleGraph (Fin N) :=
  SimpleGraph.fromRel fun i j => i ∉ D ∧ j ∉ D ∧ G.Adj i j

theorem coarseGraphComp_mem {N : ℕ} (G : SimpleGraph (Fin N)) (i j : Fin N) :
    j ∈ coarseGraphComp G i ↔ G.Reachable i j := by
  classical
  simp [coarseGraphComp]

theorem coarseGraphCut_adj {N : ℕ} {G : SimpleGraph (Fin N)} {D : Finset (Fin N)} {i j : Fin N}
    (hi : i ∉ D) (hj : j ∉ D) (h : G.Adj i j) : (coarseGraphCut G D).Adj i j := by
  exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨h.ne,Or.inl ⟨hi,hj,h⟩⟩

/-- A walk reaching a deleted endpoint from outside the deletion has a
first boundary edge; its initial segment remains in the retained graph. -/
theorem coarseGraph_first_boundary {N : ℕ} {G : SimpleGraph (Fin N)} (D : Finset (Fin N))
    {i j : Fin N} (w : G.Walk i j) (hi : i ∉ D) (hj : j ∈ D) :
    ∃ u ∉ D, ∃ v ∈ D, G.Adj u v ∧ (coarseGraphCut G D).Reachable i u := by
  induction w with
  | nil => exact (hi hj).elim
  | @cons i l j h w ih =>
    by_cases hl : l ∈ D
    · exact ⟨i,hi,l,hl,h,SimpleGraph.Reachable.rfl⟩
    · obtain ⟨u,hu,v,hv,huv,hr⟩ := ih hl hj
      exact ⟨u,hu,v,hv,huv,(coarseGraphCut_adj hi hl h).reachable.trans hr⟩

theorem coarseGraph_walk_retained {N : ℕ} {G : SimpleGraph (Fin N)} (D : Finset (Fin N))
    {i j : Fin N} (w : G.Walk i j) (h : ∀ u, G.Reachable i u → u ∉ D) :
    (coarseGraphCut G D).Reachable i j := by
  induction w with
  | nil => exact SimpleGraph.Reachable.rfl
  | @cons i l j hil w ih =>
    have hi := h i SimpleGraph.Reachable.rfl
    have hl := h l hil.reachable
    exact (coarseGraphCut_adj hi hl hil).reachable.trans (ih fun u hu => h u (hil.reachable.trans hu))

/-- If a small omission set leaves components of size at most m and the
degree into the retained graph from every centre is at most Δ, then the
original components touched by the omitted labels contain at most
(1+mΔ)|D| vertices. In particular this bounds all original oversized
components, not just the components after deletion. -/
theorem coarseGraph_cut_count {N : ℕ} (G : SimpleGraph (Fin N)) (D : Finset (Fin N)) (m Δ : ℕ)
    (hcomp : ∀ i ∉ D, (coarseGraphComp (coarseGraphCut G D) i).card ≤ m)
    (hdeg : ∀ i, ((Dᶜ).filter fun j => G.Adj i j).card ≤ Δ) :
    ((univ.filter fun i => m < (coarseGraphComp G i).card).card) ≤ D.card*(1+m*Δ) := by
  classical
  let Q := coarseGraphCut G D
  let S := D.biUnion fun v => ((Dᶜ).filter fun j => G.Adj v j).biUnion fun u => coarseGraphComp Q u
  have hS : S.card ≤ D.card*(m*Δ) := by
    refine (card_biUnion_le).trans ?_
    calc
      _ ≤ ∑ v ∈ D, (((Dᶜ).filter fun j => G.Adj v j).card*m) := by
        apply sum_le_sum
        intro v hv
        refine card_biUnion_le.trans ?_
        calc
          _ ≤ ∑ u ∈ (Dᶜ.filter fun j => G.Adj v j), m := sum_le_sum fun u hu => hcomp u (mem_compl.mp (mem_filter.mp hu).1)
          _ = _ := by simp
      _ ≤ ∑ _v ∈ D, Δ*m := sum_le_sum fun v _ => Nat.mul_le_mul_right _ (hdeg v)
      _ = _ := by simp [Nat.mul_comm]
  have hsub : (univ.filter fun i => m < (coarseGraphComp G i).card) ⊆ D ∪ S := by
    intro i hi
    by_cases hid : i ∈ D
    · exact mem_union_left _ hid
    have hbig := (mem_filter.mp hi).2
    have hhit : ∃ j ∈ D, G.Reachable i j := by
      by_contra! hh
      have hcomp' : coarseGraphComp G i ⊆ coarseGraphComp Q i := by
        intro j hj
        obtain ⟨w⟩ := (coarseGraphComp_mem G i j).mp hj
        exact (coarseGraphComp_mem Q i j).mpr (coarseGraph_walk_retained D w (fun u hu huD => hh u huD hu))
      exact (not_lt_of_ge ((card_le_card hcomp').trans (hcomp i hid))) hbig
    obtain ⟨j,hj,⟨w⟩⟩ := hhit
    obtain ⟨u,hu,v,hv,huv,hr⟩ := coarseGraph_first_boundary D w hid hj
    exact mem_union_right _ (mem_biUnion.mpr ⟨v,hv,mem_biUnion.mpr
      ⟨u,mem_filter.mpr ⟨mem_compl.mpr hu,huv.symm⟩,(coarseGraphComp_mem Q u i).mpr hr.symm⟩⟩)
  calc
    _ ≤ (D ∪ S).card := card_le_card hsub
    _ ≤ D.card+S.card := card_union_le _ _
    _ ≤ D.card+D.card*(m*Δ) := Nat.add_le_add_left hS _
    _ = _ := by ring
end ChaosF.Proofs
