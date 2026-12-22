module

public import CoulombCutoff.Long.S4Pair.ShortAverageMeasureCore

/-! Combine the stopped exceptional times of the distinct fixed-time tests.
This uses outer measure also for the event quantified over stopping times. -/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set
open scoped ENNReal

noncomputable def shortAvgTimeBudgetBad {Ω : Type*} (T : ℝ)
    (Stop : Ω → ℝ → Prop) (E : Set (ℝ × Ω)) (a : ℝ≥0∞) : Set Ω :=
  {Z | ∃ ts ∈ Icc (0 : ℝ) T, Stop Z ts ∧
    a < volume {t | t ∈ Icc (0 : ℝ) ts ∧ (t,Z) ∈ E}}

/-- Union any finite family of bad-time tests with the same stopping
condition. The thresholds, not just the initial-event probabilities, add. -/
theorem shortAvg_stopped_test_union {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (T : ℝ) (Stop : Ω → ℝ → Prop) (F : Finset ι)
    (E : ι → Set (ℝ × Ω)) (a q : ι → ℝ≥0∞)
    (h : ∀ i ∈ F, μ (shortAvgTimeBudgetBad T Stop (E i) (a i)) ≤ q i) :
    μ (shortAvgTimeBudgetBad T Stop (⋃ i ∈ F, E i) (∑ i ∈ F, a i)) ≤ ∑ i ∈ F, q i := by
  classical
  refine (measure_mono (t := ⋃ i ∈ F, shortAvgTimeBudgetBad T Stop (E i) (a i)) ?_).trans ?_
  · intro Z hZ
    obtain ⟨ts, ht, hStop, hTime⟩ := hZ
    by_contra hnone
    have hsingle : ∀ i ∈ F, volume {t | t ∈ Icc (0 : ℝ) ts ∧ (t, Z) ∈ E i} ≤ a i := by
      intro i hi
      apply le_of_not_gt
      intro hbig
      exact hnone (mem_iUnion₂.2 ⟨i, hi, ts, ht, hStop, hbig⟩)
    let K (i : ι) := {t | t ∈ Icc (0 : ℝ) ts ∧ (t,Z) ∈ E i}
    have hcov : {t | t ∈ Icc (0 : ℝ) ts ∧ (t,Z) ∈ ⋃ i ∈ F, E i} ⊆ ⋃ i ∈ F, K i := by
      intro t ht'
      obtain ⟨h₁, h₂⟩ := ht'
      obtain ⟨i, hi, hmem⟩ := mem_iUnion₂.1 h₂
      exact mem_iUnion₂.2 ⟨i, hi, h₁, hmem⟩
    apply (not_le_of_gt hTime)
    exact ((measure_mono hcov).trans (measure_biUnion_finset_le _ _)).trans (Finset.sum_le_sum hsingle)
  · exact (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum h)

end CoulombCutoff
