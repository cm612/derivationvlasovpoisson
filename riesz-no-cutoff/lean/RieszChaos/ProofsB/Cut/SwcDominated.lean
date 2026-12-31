module

public import RieszChaos.ProofsB.Cut.SwcTimeBudget
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set Filter

/-- A joint measurable representative and an offset-independent integrable
majorant give the two integrability conclusions needed by the edge sum. -/
theorem cut_swc_integrable_of_dominated {N : ℕ} {μ : Measure (Config N)}
    [IsFiniteMeasure μ] {h : ℝ} (hh : 0 ≤ h)
    {J : ℝ × Config N → ℝ} (hJ : Measurable J) {F : ℝ → Config N → ℝ}
    {K : Config N → ℝ} (hK : Integrable K μ)
    (hEq : ∀ u ∈ Icc 0 h, ∀ Z, J (u,Z) = F u Z)
    (hbound : ∀ u ∈ Icc 0 h, ∀ Z, ‖F u Z‖ ≤ K Z) :
    (∀ u ∈ Icc 0 h, Integrable (F u) μ) ∧
      IntervalIntegrable (fun u => ∫ Z, F u Z ∂μ) volume 0 h := by
  have hi (u : ℝ) (hu : u ∈ Icc 0 h) : Integrable (F u) μ := by
    have hm : Measurable (fun Z : Config N => J (u,Z)) :=
      hJ.comp (measurable_const.prodMk measurable_id)
    simp_rw [hEq u hu] at hm
    exact hK.mono' hm.aestronglyMeasurable (ae_of_all _ (hbound u hu))
  refine ⟨hi,?_⟩
  let ν := volume.restrict (Ioc 0 h)
  let f (u : ℝ) := ∫ Z, J (u,Z) ∂μ
  have hm : Measurable f := hJ.stronglyMeasurable.integral_prod_right'.measurable
  have hle (u : ℝ) (hu : u ∈ Ioc 0 h) : ‖f u‖ ≤ ∫ Z, K Z ∂μ := by
    have hu' : u ∈ Icc 0 h := ⟨hu.1.le, hu.2⟩
    dsimp [f]
    simp_rw [hEq u hu']
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono (hi u hu').norm hK (hbound u hu'))
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hh]
  have hν : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  letI := hν
  have hf : Integrable f ν := (integrable_const (∫ Z, K Z ∂μ)).mono' hm.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ hle))
  refine hf.congr ?_
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun u hu => ?_)
  dsimp [f]
  simp_rw [hEq u ⟨hu.1.le,hu.2⟩]

end RieszChaos.ProofsB
