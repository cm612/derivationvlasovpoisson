module
public import ChaosF.Section7.Proofs.SignedPrescribedColour

@[expose] public section
namespace ChaosF.S7
open MeasureTheory

/-- The physical sum over second-colour sources equals the independent
subtype sum used in the fibre estimate. Applies to vector impulses
and to scalar clipping flags. -/
theorem signed_colour_fibre_sum {N : ℕ} {A : Type*} [AddCommMonoid A]
    (c : Fin N → Bool) (v : {i // c i=true} → Phase) (z : {i // ¬c i=true} → Phase)
    (f : Phase → A) :
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => Phase) (fun i => c i=true)
    (∑ j, if c j=false then f (e.symm (v,z) j) else 0) = ∑ j, f (z j) := by
  classical
  dsimp only
  have hcol (i : Fin N) : (c i=false) ↔ ¬c i=true := by cases c i <;> decide
  simp_rw [hcol,←Finset.sum_filter,←Finset.sum_subtype_eq_sum_filter,Finset.subtype_univ]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  simp [MeasurableEquiv.piEquivPiSubtypeProd,Equiv.piEquivPiSubtypeProd_symm_apply,j.property]

end ChaosF.S7
