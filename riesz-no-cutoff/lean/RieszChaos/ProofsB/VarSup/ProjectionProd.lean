module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory
open scoped ENNReal

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'}

/-- Tilting the first factor is equivalent to tilting the product by a
density depending only on the first coordinate. -/
theorem varSup_projection_prod [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {w : Ω → ℝ} (hw : AEMeasurable w μ) :
    (μ.withDensity (fun x => ENNReal.ofReal (w x))).prod ν =
      (μ.prod ν).withDensity (fun z => ENNReal.ofReal (w z.1)) :=
  prod_withDensity_left₀ hw.ennreal_ofReal

/-- Integrating a test of the first coordinate removes the second
probability factor. -/
theorem varSup_projection_fst_integral [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {g : Ω → ℝ} (hg : AEMeasurable g μ) :
    (∫ z, g z.1 ∂μ.prod ν) = ∫ z, g z ∂μ := by
  have hmap : MeasurePreserving Prod.fst (μ.prod ν) μ := measurePreserving_fst
  have hg' : AEStronglyMeasurable g (Measure.map Prod.fst (μ.prod ν)) := by
    rw [hmap.map_eq]
    exact hg.aestronglyMeasurable
  have he := integral_map hmap.measurable.aemeasurable hg'
  rw [hmap.map_eq] at he
  exact he.symm

end RieszChaos.ProofsB
