module
public import ChaosF.Section7.Proofs.SignedMeasurableTube
public import ChaosF.Section7.Proofs.SignedTestCatalogue

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory

/-- The adaptive catalogue determines one set of receiver marks.
It is independent of the labels used by an individual tree tuple. -/
def signedPrescribedCutSet {ι : Type*} (I : Finset ι) (Q : ι → Finset Phase)
    (test : ι → Phase → Set Phase) : Set Phase :=
  ⋃ j∈I, ⋃ x∈Q j, test j x

theorem signed_prescribed_cut_set_meas {ι : Type*} (I : Finset ι) (Q : ι → Finset Phase)
    (test : ι → Phase → Set Phase) (h : ∀ j∈I, ∀ x∈Q j, MeasurableSet (test j x)) :
    MeasurableSet (signedPrescribedCutSet I Q test) := by
  exact Finset.measurableSet_biUnion I (fun j hj => Finset.measurableSet_biUnion (Q j) (h j hj))

theorem signed_prescribed_cut_labels {ι : Type*} {N : ℕ}
    (I : Finset ι) (Q : ι → Finset Phase) (test : ι → Phase → Set Phase) (Z : Fin N → Phase) :
    open Classical in
    Finset.univ.filter (fun i => Z i∈signedPrescribedCutSet I Q test) =
      I.biUnion (fun j => (Q j).biUnion (fun x => Finset.univ.filter fun i => Z i∈test j x)) := by
  classical
  ext i
  simp [signedPrescribedCutSet,Finset.mem_biUnion]

/-- A family of at most (p) tests per class can be enumerated as
a product of finite catalogues, with the complete union cost explicit. -/
theorem signed_prescribed_cut_catalogue {ι : Type*} (I : Finset ι) (tests : Finset Phase) (p : ℕ) :
    open Classical in
    let C := ↥(tests.powerset.filter fun Q => Q.card≤p)
    Fintype.card (I → C) ≤ ((p+1)*(tests.card+1)^p)^I.card := by
  classical
  dsimp only
  rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_coe]
  exact Nat.pow_le_pow_left (signed_union_catalogue tests p) _

end ChaosF.S7
