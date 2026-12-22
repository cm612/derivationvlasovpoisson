module

public import CoulombCutoff.Long.S4Pair.ShortAverageMeasureCore

/-! Combine the uniform good-time budget, the exceptional-time budget and
the nonuniform block-pair contributions without a measurability assumption
on the remainder. -/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set
open scoped ENNReal

theorem shortAvg_stopped_block_integral {ι : Type*} {T ts M : ℝ} (hts : ts ≤ T)
    {E : Set ℝ} (hE : MeasurableSet E) {A δ : ℝ≥0∞} (cost : ℝ → ℝ)
    (F : Finset ι) (I : ι → Set ℝ) (hI : ∀ j ∈ F, MeasurableSet (I j))
    (tail : ι → ℝ → ℝ≥0∞) (hta : ∀ j ∈ F, Measurable (tail j))
    (hgood : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) ts), t ∉ E →
      ∃ j ∈ F, t ∈ I j ∧ ENNReal.ofReal (cost t) ≤ A + tail j t)
    (hpoly : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), cost t ≤ M)
    (hrare : volume E ≤ δ) :
    (∫⁻ t in Icc (0 : ℝ) ts, ENNReal.ofReal (cost t)) ≤
      A * ENNReal.ofReal T + ENNReal.ofReal M * δ + ∑ j ∈ F, ∫⁻ t in I j, tail j t := by
  classical
  let wt (j : ι) := (I j).indicator (tail j)
  let env (t : ℝ) := ∑ j ∈ F, wt j t
  have hg : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) ts), t ∉ E →
      ENNReal.ofReal (cost t) ≤ A + env t := by
    filter_upwards [hgood] with t ht hn
    obtain ⟨j, hj, hij, hjbd⟩ := ht hn
    refine hjbd.trans (add_le_add le_rfl ?_)
    change tail j t ≤ ∑ k ∈ F, wt k t
    rw [← Set.indicator_of_mem hij (tail j)]
    exact Finset.single_le_sum (f := fun k => wt k t) (fun k _ => (zero_le : 0 ≤ wt k t)) hj
  refine (shortAvg_stopped_lintegral hts hE _ env hg hpoly hrare).trans ?_
  refine add_le_add le_rfl ?_
  have hwt : ∀ j ∈ F, Measurable (wt j) := fun j hj => (hta j hj).indicator (hI j hj)
  have hsum : (∫⁻ t in Icc (0 : ℝ) ts, env t) =
      ∑ j ∈ F, ∫⁻ t in Icc (0 : ℝ) ts, wt j t := by
    simpa only [env, Finset.sum_apply] using
      (lintegral_finsetSum (μ := volume.restrict (Icc (0 : ℝ) ts)) F hwt)
  rw [hsum]
  refine Finset.sum_le_sum fun j hj => ?_
  change (∫⁻ t in Icc (0 : ℝ) ts, (I j).indicator (tail j) t) ≤ _
  rw [setLIntegral_indicator (hI j hj)]
  exact lintegral_mono' (Measure.restrict_mono inter_subset_left le_rfl) le_rfl

/-- Null initial marks may be discarded even when the event is formulated
as an existential over stopping times and only its outer measure is used. -/
theorem shortAvg_outer_event_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {P : Ω → Prop} (hP : ∀ᵐ x ∂μ, P x) {E : Set Ω} {ι : Type*}
    (F : Finset ι) (bad : ι → Set Ω)
    (hcover : ∀ x ∈ E, P x → ∃ j ∈ F, x ∈ bad j) :
    μ E ≤ ∑ j ∈ F, μ (bad j) := by
  have hn : μ {x | ¬ P x} = 0 := ae_iff.1 hP
  have hsub : E ⊆ (⋃ j ∈ F, bad j) ∪ {x | ¬ P x} := by
    intro x hx
    by_cases hp : P x
    · obtain ⟨j, hj, he⟩ := hcover x hx hp
      exact Or.inl (mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hj, he⟩⟩)
    · exact Or.inr hp
  calc
    μ E ≤ μ ((⋃ j ∈ F, bad j) ∪ {x | ¬ P x}) := measure_mono hsub
    _ ≤ μ (⋃ j ∈ F, bad j) + μ {x | ¬ P x} := measure_union_le _ _
    _ ≤ _ := by rw [hn, add_zero]; exact measure_biUnion_finset_le _ _

end CoulombCutoff

