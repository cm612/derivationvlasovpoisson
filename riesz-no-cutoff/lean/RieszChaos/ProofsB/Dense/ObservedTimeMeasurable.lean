module

public import RieszChaos.ProofsB.Dense.JointObservedAffinity

/-! # Time measurability on the observation interval of the fixed datum -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory

/-- The exact observed affinity is measurable on the time strip. The
frozen data impose no measurability on the profile outside the strip. -/
theorem dense_observed_affinity_measurableOn {T : ℝ} {x : FixedDatumRaw}
    (hx : IsSmoothFixedDatum T x) (N k : ℕ) (c : FixedQChoice) :
    Measurable (fun t : fixedTimeInterval T =>
      denseActualMarginalAffinity c N k (fixedDatumFlows x N) (fixedDatumProfile x) t) := by
  classical
  let Ω := fixedTimeInterval T
  let g := fixedDatumProfile x
  by_cases hk : k≤N
  · have hprofile : Measurable (fun p : Ω×Phase=>g p.1 p.2) := by
      apply Continuous.measurable
      exact hx.classical.contDiffOn.continuousOn.comp_continuous
        (continuous_subtype_val.comp continuous_fst |>.prodMk continuous_snd)
        (fun p=>⟨p.1.2,mem_univ _⟩)
    have hq : Measurable (fun p : Ω×Phase=>fixedQ c g N p.1 p.2) := by
      cases c
      · exact hprofile
      · simp only [fixedQ_mixture]
        exact (hprofile.const_mul _).add ((fixedW_measurable.comp measurable_snd).const_mul _)
    have hg₀ : Measurable (g 0) := by
      change Measurable (fixedDatumProfile x 0)
      rw [hx.initial_eq]
      exact hx.contDiff_initial.continuous.measurable
    have hm := dense_joint_observed_affinity (Ω:=Ω) (f:=fun _=>g 0)
      (q:=fun t : Ω=>fixedQ c g N t) (t:=fun t : Ω=>(t:ℝ)) hk (hx.flows N) measurable_subtype_coe
      (hg₀.comp measurable_snd) hq (fun _ z=>(hx.positive 0 ⟨le_rfl,hx.hT.le⟩ z).le)
    simpa only [denseActualMarginalAffinity,dite_eq_left hk,fixedReferenceMarginalLaw,
      fixedReferenceMeasure,initialProductLaw,Function.comp_apply] using hm
  · simp only [denseActualMarginalAffinity,dite_eq_right hk]
    exact measurable_const

end RieszChaos.ProofsB
