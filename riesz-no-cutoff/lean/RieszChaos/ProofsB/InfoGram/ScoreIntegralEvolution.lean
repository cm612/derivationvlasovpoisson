module

public import RieszChaos.ProofsB.InfoGram.ScoreEvolution

/-! # The transported parameter score can be identified in integral form -/

@[expose] public section
namespace RieszChaos
open Set MeasureTheory

/-- The parametrized nonlinear score need only satisfy the Bochner
integral equation. Its right derivative and equality to the propagator
then follow, avoiding a separate pointwise-to-L² derivative limit. -/
theorem infoGram_score_evolution_from_integral {μ : Measure Phase} {a b : ℝ}
    {K : ℝ→Phase→Phase→ℝ}
    {T : ℝ→(Lp ℝ 2 μ→L[ℝ]Lp ℝ 2 μ)}
    {U : ℝ→ℝ→(Lp ℝ 2 μ→L[ℝ]Lp ℝ 2 μ)}
    (hU : IsLinearisedPropagator (Icc a b) K T U)
    (hT : ContinuousOn T (Icc a b)) (hab : a≤b) (w : ℝ→Lp ℝ 2 μ)
    (hi : IntervalIntegrable (fun s=>T s (w s)) volume a b)
    (he : ∀ t∈Icc a b,w t=w a-∫ s in a..t,T s (w s)) :
    ∀ t∈Icc a b,w t=U t a (w a) := by
  let P (t : ℝ) := w a-∫ s in a..t,T s (w s)
  have hc := intervalIntegral.continuousOn_primitive_interval' hi Set.left_mem_uIcc
  rw [uIcc_of_le hab] at hc
  have hP : ContinuousOn P (Icc a b) := continuousOn_const.sub hc
  have hw : ContinuousOn w (Icc a b) := hP.congr (fun t ht=>he t ht)
  apply infoGram_score_evolution hU hT hab w hw
  intro r hr
  have hr' : r∈Icc a b := Ico_subset_Icc_self hr
  let _ : Fact (r∈Icc a b) := ⟨hr'⟩
  have hcomp : ContinuousOn (fun s=>T s (w s)) (Icc a b) := hT.clm_apply hw
  have ha : a∈Icc a b := ⟨le_rfl,hab⟩
  have hI : IntervalIntegrable (fun s=>T s (w s)) volume a r := by
    apply hi.mono_set
    rw [uIcc_of_le hr.1,uIcc_of_le hab]
    exact Icc_subset_Icc_right hr'.2
  have hd : HasDerivWithinAt P (-(T r) (w r)) (Ici r) r := by
    apply HasDerivWithinAt.mono_of_mem_nhdsWithin _ (Icc_mem_nhdsGE_of_mem hr)
    exact (intervalIntegral.integral_hasDerivWithinAt_right hI
      (hcomp.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r)
      (hcomp.continuousWithinAt hr')).const_sub _
  refine hd.congr_of_eventuallyEq ?_ (he r hr')
  filter_upwards [Icc_mem_nhdsGE_of_mem hr] with t ht
  exact he t ht

end RieszChaos
