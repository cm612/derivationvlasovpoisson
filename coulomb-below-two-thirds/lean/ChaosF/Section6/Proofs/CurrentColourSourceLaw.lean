module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Classical

/-- The complementary source-colour marginal is its exact independent
product law. It permits applying a bound stated for N independent
marks to an arbitrary subset of the labels. -/
theorem current_colour_source_law {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (p : ι→Prop) [DecidablePred p] :
    MeasurePreserving (fun Z : ι→α=>fun i : {i // ¬p i}=>Z i.val)
      (Measure.pi fun _ : ι=>μ) (Measure.pi fun _ : {i // ¬p i}=>μ) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι=>α) p
  have hE := measurePreserving_piEquivPiSubtypeProd (fun _ : ι=>μ) p
  have hS : MeasurePreserving Prod.snd ((Measure.pi fun _ : {i // p i}=>μ).prod
      (Measure.pi fun _ : {i // ¬p i}=>μ)) (Measure.pi fun _ : {i // ¬p i}=>μ) := measurePreserving_snd
  convert hS.comp hE using 1
  rfl

end ChaosF.Proofs
