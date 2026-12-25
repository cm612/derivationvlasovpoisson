module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Classical
open scoped ENNReal

/-- Pass a uniform conditional-fibre probability estimate back to
the full product sample. The tested event is measurable on the
full space; no measurable choice of a good fibre witness is needed. -/
theorem mid_fibre_measure {α : Type} [MeasurableSpace α] {ι : Type} [Fintype ι] [DecidableEq ι]
    (μ : Measure α) [IsProbabilityMeasure μ] (I : Finset ι)
    (E : Set (ι→α)) (hE : MeasurableSet E) (p : ℝ≥0∞)
    (hslice : let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι=>α) (fun i=>i∈I)
      ∀ y : {i // i∉I}→α,
        (Measure.pi fun _ : {i // i∈I}=>μ) ((fun x => e.symm (x,y)) ⁻¹' E)≤p) :
    (Measure.pi fun _ : ι=>μ) E≤p := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι=>α) (fun i=>i∈I)
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : ι=>μ) (fun i=>i∈I)
  have hE' : MeasurableSet (e.symm ⁻¹' E) := hE.preimage e.symm.measurable
  have hpre : E=e ⁻¹' (e.symm ⁻¹' E) := by ext x; simp
  rw [hpre,hmp.measure_preimage hE'.nullMeasurableSet,Measure.prod_apply_symm hE']
  apply le_of_le_of_eq (lintegral_mono ?_ : _≤∫⁻ _y,p ∂(Measure.pi fun _ : {i // i∉I}=>μ))
  · simp
  · intro y
    dsimp only
    convert hslice y using 2
    · congr 1
      exact Subsingleton.elim _ _
    · rfl

end ChaosF.Proofs
