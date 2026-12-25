module
public import ChaosF.Section6.Proofs.InitialMeas
public import ChaosF.Section6.Proofs.CurrentColourEdgesMeas

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset ChaosF.S6 Classical

/-- Pairwise version of the coarse adjacency, for red-only degree
selection. It does not inspect any source-colour mark. -/
def currentCoarseAdj (F : Pred) {N : ℕ} (s A : ℝ) (z w : Phase) : Prop :=
  ∃ t∈Icc F.α F.θ, ‖(F.E.φ t s z).1-(F.E.φ t s w).1‖≤A*scRf N

theorem current_coarse_adj_symm {F : Pred} {N : ℕ} (s A : ℝ) (z w : Phase) :
    currentCoarseAdj F (N:=N) s A z w→currentCoarseAdj F (N:=N) s A w z := by
  rintro ⟨t,ht,h⟩
  exact ⟨t,ht,by rwa [norm_sub_rev]⟩

theorem current_coarse_adj_eq {F : Pred} {N : ℕ} (s A : ℝ) (Z : Config N) (i j : Fin N)
    (hij : i≠j) :
    currentCoarseAdj F (N:=N) s A (Z i) (Z j) ↔ (F.cgraph s Z A).Adj i j := by
  rw [Pred.cgraph,SimpleGraph.fromRel_adj]
  constructor
  · intro h
    exact ⟨hij,Or.inl h⟩
  · rintro ⟨_,h|h⟩
    · exact h
    · exact current_coarse_adj_symm s A _ _ h

theorem current_coarse_adj_meas {F : Pred} {N : ℕ} (s A : ℝ)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) (hF : F.Setup s P Bs T pad Cf cf N)
    (hpad : scTau N≤pad/2) :
    MeasurableSet {p : Phase×Phase | currentCoarseAdj F (N:=N) s A p.1 p.2} := by
  let i : Fin N := ⟨0,by have := hF.two; omega⟩
  let j : Fin N := ⟨1,by have := hF.two; omega⟩
  have hij : i≠j := by intro he; have := congrArg Fin.val he; contradiction
  let Z := fun p : Phase×Phase=>fun k : Fin N=>if k=i then p.1 else p.2
  have hZm : Measurable Z := measurable_pi_iff.mpr fun k=>by
    by_cases hk : k=i
    · simpa [Z,hk] using (measurable_fst : Measurable (Prod.fst : Phase×Phase→Phase))
    · simpa [Z,hk] using (measurable_snd : Measurable (Prod.snd : Phase×Phase→Phase))
  have hEq : {p : Phase×Phase | currentCoarseAdj F (N:=N) s A p.1 p.2}=
      Z ⁻¹' {Z : Config N | (F.cgraph s Z A).Adj i j} := by
    ext p
    change currentCoarseAdj F (N:=N) s A p.1 p.2↔(F.cgraph s (Z p) A).Adj i j
    rw [←current_coarse_adj_eq s A (Z p) i j hij]
    simp [Z,hij.symm]
  rw [hEq]
  exact hZm (initial_graph_adj_meas s A P Bs T pad Cf cf hF hpad i j)

/-- Full canonical membership supplies the full degree bound, even
before the protected receiver deletion. -/
theorem current_coarse_canon_degree {F : Pred} {N : ℕ} (s A : ℝ)
    (Z : Config N) (m : ℕ) (i : Fin N) (hi : i∈F.canon s Z A m) :
    (currentRedNeighbours Z Finset.univ (currentCoarseAdj F (N:=N) s A) i).card≤m := by
  have hsub : currentRedNeighbours Z Finset.univ (currentCoarseAdj F (N:=N) s A) i⊆F.ccomp s Z A i := by
    intro j hj
    obtain ⟨_,hne,hadj⟩ := Finset.mem_filter.mp hj
    have hadj' := (current_coarse_adj_eq s A Z i j hne.symm).mp hadj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hadj'.reachable⟩
  exact (Finset.card_le_card hsub).trans (Finset.mem_filter.mp hi).2.1

end ChaosF.Proofs
