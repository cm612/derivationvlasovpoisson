module
public import ChaosF.Section6.Proofs.CoarseClean
public import ChaosF.MathlibImports

@[expose] public section
namespace ChaosF.Proofs
open Finset ChaosF.S6 Classical
set_option backward.isDefEq.respectTransparency false

/-- Pair colours may be chosen by the ranks of their endpoints inside
each connected component. Different components reuse all colours. -/
theorem initial_component_colours {N m : ℕ} (G : SimpleGraph (Fin N))
    (S : Finset (Fin N)) (C : Fin N → Finset (Fin N))
    (hC : ∀ i j, j ∈ C i ↔ G.Reachable i j)
    (hcard : ∀ i ∈ S, (C i).card ≤ m) :
    ∃ color : Fin N × Fin N → Fin (m+1) × Fin (m+1),
      ∀ e f : Fin N × Fin N, e.1∈S → f.1∈S → G.Adj e.1 e.2 → G.Adj f.1 f.2 →
        color e = color f → e ≠ f → e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2 := by
  classical
  let rank := fun (T : Finset (Fin N)) (i : Fin N) => (T.filter fun j => j < i).card
  have hrank (T : Finset (Fin N)) (i : Fin N) (hi : i ∈ T) : rank T i < T.card := by
    apply card_lt_card
    exact Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,fun he => by
      have hh : i∈T.filter (fun j => j < i) := by rw [he]; exact hi
      exact (lt_irrefl i) (mem_filter.mp hh).2⟩
  have hinj (T : Finset (Fin N)) (i j : Fin N) (hi : i∈T) (hj : j∈T) (he : rank T i=rank T j) : i=j := by
    by_contra! hh
    have hlt (i j : Fin N) (hi : i∈T) (hij : i<j) : rank T i < rank T j := by
      apply card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
      · intro l hl; exact mem_filter.mpr ⟨(mem_filter.mp hl).1,((mem_filter.mp hl).2.trans hij)⟩
      · intro heq
        have hm : i∈T.filter (fun l => l < j) := mem_filter.mpr ⟨hi,hij⟩
        rw [←heq] at hm
        exact (lt_irrefl i) (mem_filter.mp hm).2
    rcases lt_or_gt_of_ne hh with hij|hji
    · have := hlt i j hi hij
      omega
    · have := hlt j i hj hji
      omega
  have hEq (i j : Fin N) (hij : G.Reachable i j) : C i=C j := by
    ext l
    rw [hC,hC]
    exact ⟨hij.symm.trans,hij.trans⟩
  let colRank := fun e : Fin N × Fin N => (rank (C e.1) e.1,rank (C e.1) e.2)
  let color : Fin N × Fin N → Fin (m+1) × Fin (m+1) := fun e =>
    if h : (colRank e).1 < m+1 ∧ (colRank e).2 < m+1 then (⟨(colRank e).1,h.1⟩,⟨(colRank e).2,h.2⟩) else (0,0)
  refine ⟨color,?_⟩
  intro e f he hf heA hfA hc hne
  have hvalid (e : Fin N × Fin N) (he : e.1∈S) (ha : G.Adj e.1 e.2) :
      rank (C e.1) e.1 < m ∧ rank (C e.1) e.2 < m := by
    exact ⟨(hrank _ _ ((hC _ _).mpr SimpleGraph.Reachable.rfl)).trans_le (hcard _ he),
      (hrank _ _ ((hC _ _).mpr ha.reachable)).trans_le (hcard _ he)⟩
  obtain ⟨he1,he2⟩ := hvalid e he heA
  obtain ⟨hf1,hf2⟩ := hvalid f hf hfA
  have hCe : (colRank e).1 < m+1 ∧ (colRank e).2 < m+1 := ⟨by unfold colRank; omega,by unfold colRank; omega⟩
  have hCf : (colRank f).1 < m+1 ∧ (colRank f).2 < m+1 := ⟨by unfold colRank; omega,by unfold colRank; omega⟩
  have hpair : rank (C e.1) e.1 = rank (C f.1) f.1 ∧ rank (C e.1) e.2 = rank (C f.1) f.2 := by
    unfold color at hc
    rw [dif_pos hCe,dif_pos hCf] at hc
    exact ⟨congrArg (fun p : Fin (m+1) × Fin (m+1) => p.1.val) hc,congrArg (fun p : Fin (m+1) × Fin (m+1) => p.2.val) hc⟩
  have hdis (hh : G.Reachable e.1 f.1) : False := by
    have hCeq := hEq e.1 f.1 hh
    have h1 := hinj (C e.1) e.1 f.1 ((hC _ _).mpr SimpleGraph.Reachable.rfl) ((hC _ _).mpr hh) (by simpa only [← hCeq] using hpair.1)
    have h2 := hinj (C e.1) e.2 f.2 ((hC _ _).mpr heA.reachable) ((hC _ _).mpr (hh.trans hfA.reachable)) (by simpa only [← hCeq] using hpair.2)
    exact hne (Prod.ext h1 h2)
  refine ⟨fun h => hdis (h ▸ SimpleGraph.Reachable.rfl),fun h => hdis (h ▸ hfA.reachable.symm),
    fun h => hdis (h ▸ heA.reachable),fun h => hdis (heA.reachable.trans (h ▸ hfA.reachable.symm))⟩
end ChaosF.Proofs
