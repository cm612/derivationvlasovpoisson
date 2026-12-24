module
public import ChaosF.Section4.Proofs.FreeForestCount

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Finset Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- The union of large components supplies one fixed-subset parent
forest witness with sufficiently few roots. -/
theorem free_bad_witness {α : Type*} {N : ℕ} (E : α → α → Prop)
    (hsym : ∀ x y, E x y ↔ E y x) (Z : Fin N → α) (m : ℕ) :
    let G := SimpleGraph.fromRel fun i j => E (Z i) (Z j)
    let S := univ.filter fun i => m < (coarseGraphComp G i).card
    Z ∈ freeSubsetEvent E m S := by
  classical
  let G := SimpleGraph.fromRel fun i j => E (Z i) (Z j)
  let S := univ.filter fun i => m < (coarseGraphComp G i).card
  have hclosed (i : Fin N) (hi : i∈S) (j : Fin N) (hij : G.Reachable i j) : j∈S := by
    have hC : coarseGraphComp G i=coarseGraphComp G j := by
      ext k
      simp only [coarseGraphComp_mem]
      exact ⟨hij.symm.trans,hij.trans⟩
    exact mem_filter.mpr ⟨mem_univ _,by rw [←hC]; exact (mem_filter.mp hi).2⟩
  have hlarge (i : Fin N) (hi : i∈S) : m+1 ≤ (coarseGraphComp G i).card :=
    (mem_filter.mp hi).2
  obtain ⟨p,r,hp,hroots⟩ := free_forest_witness G S m hclosed hlarge
  let e := freeIndex S
  let q := fun i => e.symm (p (e i))
  have hq (i : Fin S.card) : q i=i ↔ p (e i)=e i := Equiv.symm_apply_eq e
  have hcard : (univ.filter fun i => q i=i).card = (univ.filter fun i : S => p i=i).card := by
    apply card_bij (fun i _ => e i)
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _,(hq i).mp (mem_filter.mp hi).2⟩
    · intro i _ j _ h
      exact e.injective h
    · intro i hi
      refine ⟨e.symm i,mem_filter.mpr ⟨mem_univ _,(hq _).mpr (by simpa using (mem_filter.mp hi).2)⟩,e.apply_symm_apply i⟩
  change Z ∈ freeSubsetEvent E m S
  refine ⟨q,⟨by rw [hcard]; exact hroots,fun i => r (e i),?_⟩,?_⟩
  · intro i hi
    have hh := hp (e i) (fun h => hi ((hq i).mpr h))
    simpa [q] using hh.2
  · intro i hi
    have hh := hp (e i) (fun h => hi ((hq i).mpr h))
    have hadj : G.Adj (e (q i)).val (e i).val := by simpa [q] using hh.1
    have hx := (SimpleGraph.fromRel_adj ..).mp hadj
    exact hx.2.elim id (hsym _ _).mpr

end ChaosF.Proofs
