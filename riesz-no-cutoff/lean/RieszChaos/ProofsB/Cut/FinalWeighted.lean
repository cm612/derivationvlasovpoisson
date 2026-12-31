module

public import RieszChaos.ProofsB.Cut.FinalPair

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory

/-- Fubini with a configuration multiplier. The second moment is taken after
the absolute time integral, as in the first repetition estimate. -/
theorem cut_final_weighted_joint {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {h : ℝ} (hh : 0 ≤ h)
    {F : ℝ → X → ℝ} (hm : Measurable (fun p : X × ℝ => F p.2 p.1))
    (hc : ∀ Z, ContinuousOn (fun u => F u Z) (Icc 0 h))
    (hi : Integrable (fun Z => (∫ u in (0:ℝ)..h, |F u Z|)^2) μ)
    {W : X → ℝ} (hw : MemLp W 2 μ) :
    Integrable (fun p : ℝ × X => W p.2 * F p.1 p.2)
      ((volume.restrict (Ioc 0 h)).prod μ) := by
  let ν := volume.restrict (Ioc 0 h)
  have hi' : Integrable (fun Z => (∫ u, ‖F u Z‖ ∂ν)^2) μ := by
    simpa only [ν,Real.norm_eq_abs,intervalIntegral.integral_of_le hh] using hi
  have hm' : AEStronglyMeasurable (fun Z => ∫ u, ‖F u Z‖ ∂ν) μ :=
    hm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
  have h₂ := (memLp_two_iff_integrable_sq hm').2 hi'
  have hν : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hmW : AEStronglyMeasurable (fun p : X × ℝ => W p.1 * F p.2 p.1) (μ.prod ν) :=
    (hw.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).mul hm.aestronglyMeasurable
  have hj : Integrable (fun p : X × ℝ => W p.1 * F p.2 p.1) (μ.prod ν) := by
    apply (integrable_prod_iff hmW).mpr
    constructor
    · exact ae_of_all _ fun Z =>
        ((hc Z).integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul (W Z)
    · simp only [norm_mul,integral_const_mul]
      exact hw.norm.integrable_mul h₂
  exact hj.swap

end RieszChaos.ProofsB
