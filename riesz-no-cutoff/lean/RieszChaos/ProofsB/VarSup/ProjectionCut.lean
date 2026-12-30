module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Filter
open scoped Topology

/-- Positive truncation levels approximate the integral of a nonnegative
integrable function from below. -/
theorem varSup_projection_cut {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ)
    (hn : ∀ z, 0 ≤ X z) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ (∫ z, X z ∂μ) - ε < ∫ z, min (X z) K ∂μ := by
  let F (n : ℕ) (z : Ω) := min (X z) ((n : ℝ) + 1)
  have hlim : Tendsto (fun n => ∫ z, F n z ∂μ) atTop (𝓝 (∫ z, X z ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence X ?_ hX ?_ ?_
    · intro n
      exact (hX.aestronglyMeasurable.aemeasurable.min aemeasurable_const).aestronglyMeasurable
    · intro n
      exact Eventually.of_forall fun z => by
        have hnonneg : 0 ≤ F n z := le_min (hn z) (by positivity)
        rw [Real.norm_of_nonneg hnonneg]
        exact min_le_left _ _
    · refine Eventually.of_forall fun z => tendsto_const_nhds.congr' ?_
      obtain ⟨m, hm⟩ := exists_nat_ge (X z)
      filter_upwards [eventually_ge_atTop m] with n hn
      have hbound : X z ≤ (n : ℝ) + 1 :=
        hm.trans ((Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one))
      exact (min_eq_left hbound).symm
  obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds (sub_lt_self _ hε))).exists
  exact ⟨(n : ℝ) + 1, by positivity, hn⟩

/-- Capping an overlap at a positive level can only decrease its integral. -/
theorem varSup_projection_overlap {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {L R : Ω → ℝ} (hL : Integrable L μ) (hR : AEMeasurable R μ)
    (hl : ∀ z, 0 ≤ L z) (hr : ∀ z, 0 ≤ R z) {K : ℝ} (hK : 0 < K) :
    (∫ z, min (min (L z) (R z)) K ∂μ) ≤ ∫ z, min (L z) (R z) ∂μ := by
  let P (z : Ω) := min (L z) (R z)
  have hp (z : Ω) : 0 ≤ P z := le_min (hl z) (hr z)
  have hm : AEMeasurable P μ := hL.aestronglyMeasurable.aemeasurable.min hR
  have hi : Integrable P μ := hL.mono' hm.aestronglyMeasurable (Eventually.of_forall fun z => by
    rw [Real.norm_of_nonneg (hp z)]
    exact min_le_left _ _)
  have hk : Integrable (fun z => min (P z) K) μ := hi.mono'
    (hm.min aemeasurable_const).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (le_min (hp z) hK.le)]
      exact min_le_left _ _)
  exact integral_mono hk hi fun _ => min_le_left _ _

end RieszChaos.ProofsB
