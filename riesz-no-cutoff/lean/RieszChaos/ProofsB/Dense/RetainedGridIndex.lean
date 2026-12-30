module

public import RieszChaos.ProofsB.Dense.EncounterMatrix

/-! # The selected grid is a genuine principal submatrix -/

@[expose] public section
namespace RieszChaos.ProofsB

noncomputable def denseRetainedCen (C : Finset Phase)
    (i : Fin (Fintype.card {x // x∈C})) : Phase :=
  ((Fintype.equivFin {x // x∈C}).symm i).1

/-- Use the exact lattice index map induced by retaining a finite
subset, not a second artificial test family. -/
noncomputable def denseRetainedGridEmbedding {C : Finset Phase} {R : ℝ} {m : ℕ}
    (hC : C ⊆ tbCentres R m) :
      Fin (Fintype.card {x // x∈C}) ↪ Fin (Fintype.card {x // x∈tbCentres R m}) :=
  (Fintype.equivFin {x // x∈C}).symm.toEmbedding.trans
    ((⟨fun x : {x // x∈C} => ⟨x.1,hC x.2⟩,fun _ _ h=>Subtype.ext (congrArg (fun z : {x // x∈tbCentres R m} => z.1) h)⟩ :
      {x // x∈C} ↪ {x // x∈tbCentres R m}).trans (Fintype.equivFin _).toEmbedding)

@[simp] theorem dense_retained_grid_embedding_centre {C : Finset Phase} {R : ℝ} {m : ℕ}
    (hC : C ⊆ tbCentres R m) (i : Fin (Fintype.card {x // x∈C})) :
    tbCen R m (denseRetainedGridEmbedding hC i)=denseRetainedCen C i := by
  simp only [tbCen,denseRetainedGridEmbedding,Function.Embedding.trans_apply,
    Equiv.toEmbedding_apply,Equiv.symm_apply_apply,denseRetainedCen]
  rfl

theorem dense_sum_retained_centres (C : Finset Phase) (F : Phase→ℝ) :
    ∑ a∈C,F a = ∑ i,F (denseRetainedCen C i) := by
  rw [← Finset.sum_coe_sort C F]
  exact (Equiv.sum_comp (Fintype.equivFin {x // x∈C}).symm (fun a=>F a.1)).symm

end RieszChaos.ProofsB
