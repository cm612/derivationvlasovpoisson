module
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory
open scoped ENNReal

/-- The product of fine-visit indicators is the common event.
This allows the offset-volume bound to be used directly as a
disjoint product moment. -/
theorem cur_indicator_product {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (μ : Measure α) (E : ι→Set α) (hE : ∀ i,MeasurableSet (E i)) :
    ∫⁻ x,∏ i,(E i).indicator (1 : α→ℝ≥0∞) x ∂μ=μ (⋂ i,E i) := by
  classical
  have he : (fun x=>∏ i,(E i).indicator (1 : α→ℝ≥0∞) x)=(⋂ i,E i).indicator (1 : α→ℝ≥0∞) := by
    funext x
    by_cases hx : ∀ i,x∈E i
    · rw [indicator_of_mem (Set.mem_iInter.mpr hx)]
      simp [indicator_of_mem,hx]
    · have hh : x∉⋂ i,E i := fun h=>hx (Set.mem_iInter.mp h)
      rw [indicator_of_notMem hh]
      push Not at hx
      obtain ⟨i,hi⟩ := hx
      exact Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)
  rw [he,lintegral_indicator_one (MeasurableSet.iInter hE)]

end ChaosF.Proofs
