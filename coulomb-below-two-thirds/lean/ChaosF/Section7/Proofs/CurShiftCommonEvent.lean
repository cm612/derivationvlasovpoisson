module
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical
open scoped ENNReal

/-- Finite intersection of confidence events, retaining the exact
number of tests. The conclusion holds simultaneously on one
measurable witness. -/
theorem cur_common_event {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (δ : ℝ≥0∞) (Q : ι→Ω→Prop)
    (hQ : ∀ i,∃ G : Set Ω,MeasurableSet G ∧ μ Gᶜ≤δ ∧ ∀ x∈G,Q i x) :
    ∃ G : Set Ω,MeasurableSet G ∧ μ Gᶜ≤(Fintype.card ι:ℝ≥0∞)*δ ∧
      ∀ x∈G,∀ i,Q i x := by
  classical
  choose G hGm hGp hG using hQ
  refine ⟨⋂ i,G i,MeasurableSet.iInter hGm,?_,?_⟩
  · rw [Set.compl_iInter]
    calc
      _ ≤ ∑ i,μ (G i)ᶜ := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _i : ι,δ := Finset.sum_le_sum fun i _=>hGp i
      _ = _ := by simp [nsmul_eq_mul]
  · intro x hx i
    exact hG i x (Set.mem_iInter.mp hx i)

end ChaosF.Proofs
