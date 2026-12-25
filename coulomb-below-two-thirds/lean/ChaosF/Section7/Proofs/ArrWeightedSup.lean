module

public import ChaosF.Section7.Proofs.ArrWeightedIncrements
public import Mathlib.Topology.MetricSpace.Lipschitz

/-! # Measurability of the maximal centered impulse -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set
open scoped NNReal

private theorem arr_weighted_sup_meas {Ω : Type*} [MeasurableSpace Ω]
    (A : Ω → ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hc : ∀ z, ContinuousOn (A z) (Icc a b))
    (hm : ∀ t ∈ Icc a b, Measurable (fun z => A z t)) :
    Measurable (fun z => sSup (A z '' Icc a b)) ∧
      ∀ z, BddAbove (A z '' Icc a b) := by
  classical
  have hB (z : Ω) : BddAbove (A z '' Icc a b) :=
    (isCompact_Icc.image_of_continuousOn (hc z)).bddAbove
  obtain ⟨D,hDcount,hDsub,hDdense⟩ := TopologicalSpace.exists_countable_dense_subset (Icc a b)
  refine ⟨measurable_of_Ioi fun r => ?_,hB⟩
  have heq :
      (fun z => sSup (A z '' Icc a b)) ⁻¹' Ioi r = ⋃ t ∈ D, {z | r < A z t} := by
    ext z
    simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_ofPred_eq]
    constructor
    · intro hz
      by_contra! hn
      have hclosed : IsClosed (Icc a b ∩ A z ⁻¹' Iic r) :=
        (hc z).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have hsub : D ⊆ Icc a b ∩ A z ⁻¹' Iic r := fun t ht =>
        ⟨hDsub ht, hn t ht⟩
      have hub : sSup (A z '' Icc a b) ≤ r := by
        refine csSup_le ((nonempty_Icc.mpr hab).image (A z)) ?_
        rintro _ ⟨t,ht,rfl⟩
        exact (closure_minimal hsub hclosed (hDdense ht)).2
      exact (not_lt_of_ge hub) hz
    · rintro ⟨t,ht,htr⟩
      exact htr.trans_le (le_csSup (hB z) (mem_image_of_mem (A z) (hDsub ht)))
  rw [heq]
  exact MeasurableSet.biUnion hDcount fun t ht =>
    measurableSet_lt measurable_const (hm t (hDsub ht))

theorem arr_weighted_sup {α : Type} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {N : ℕ} (J : Finset (Fin N)) (g : ℝ → α → Pos)
    (hg : Measurable (Function.uncurry g)) {a b M : ℝ} (hab : a ≤ b) (hM : 0 ≤ M)
    (hb : ∀ u ∈ Icc a b, ∀ z, ‖g u z‖ ≤ M) :
    Measurable (fun Z => sSup ((fun t => ‖arr_weighted_Z μ J g a t Z‖) '' Icc a b)) ∧
      ∀ Z, BddAbove ((fun t => ‖arr_weighted_Z μ J g a t Z‖) '' Icc a b) := by
  obtain ⟨hFm,hinc⟩ := arr_weighted_increments μ J g hg hab hM hb
  let F := arr_weighted_Z μ J g a
  have hlim (Z : Fin N → α) : ContinuousOn (fun t => F t Z) (Icc a b) := by
    let K : ℝ≥0 := ⟨2*N*M, by positivity⟩
    apply (show LipschitzOnWith K (fun t => F t Z) (Icc a b) from ?_).continuousOn
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    change dist (F s Z) (F t Z) ≤ (2*N*M)*dist s t
    rcases le_total s t with hst | hts
    · rw [dist_comm (F s Z) (F t Z), dist_eq_norm, dist_comm s t,
        Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)]
      exact (hinc s hs t ⟨hst,ht.2⟩).1 Z
    · rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts)]
      exact (hinc t ht s ⟨hts,hs.2⟩).1 Z
  exact arr_weighted_sup_meas (fun Z t => ‖F t Z‖) hab
    (fun Z => (hlim Z).norm) (fun t ht => (hFm t ht).norm)

end ChaosF.Proofs
