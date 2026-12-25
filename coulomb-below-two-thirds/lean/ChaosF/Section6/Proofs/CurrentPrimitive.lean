module
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
namespace ChaosF.Proofs
open Set Filter MeasureTheory
open scoped Topology

/-- A continuous forcing has a continuously differentiable displacement,
with the usual impulse as its derivative. -/
theorem current_primitive_c1 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (f : ℝ→V) (a : ℝ) (hf : Continuous f) :
    ContDiff ℝ 1 (fun t=>∫ u in a..t,(t-u) • f u) ∧
      ∀ t, HasDerivAt (fun t=>∫ u in a..t,(t-u) • f u) (∫ u in a..t,f u) t := by
  let P := fun t=>∫ u in a..t,f u
  let Q := fun t=>∫ u in a..t,u • f u
  have huf : Continuous (fun u=>u • f u) := continuous_id.smul hf
  have hP (t : ℝ) : HasDerivAt P (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hQ (t : ℝ) : HasDerivAt Q (t • f t) t :=
    intervalIntegral.integral_hasDerivAt_right (huf.intervalIntegrable _ _)
      huf.aestronglyMeasurable.stronglyMeasurableAtFilter huf.continuousAt
  have he (t : ℝ) : (∫ u in a..t,(t-u) • f u)=t • P t-Q t := by
    simp_rw [sub_smul]
    have h := intervalIntegral.integral_sub (f:=fun u : ℝ=>t • f u) (g:=fun u : ℝ=>u • f u)
      (a:=a) (b:=t) (μ:=volume)
      ((continuous_const.smul hf : Continuous (fun u=>t • f u)).intervalIntegrable _ _)
      (huf.intervalIntegrable _ _)
    refine h.trans ?_
    change (∫ u in a..t,t • f u)-Q t=t • P t-Q t
    rw [intervalIntegral.integral_smul]
  have hder (t : ℝ) : HasDerivAt (fun t=>∫ u in a..t,(t-u) • f u) (P t) t := by
    have h := ((hasDerivAt_id t).smul (hP t)).sub (hQ t)
    have hs : t • f t+(1:ℝ) • P t-t • f t=P t := by rw [one_smul]; abel
    change HasDerivAt (fun u=>u • P u-Q u) (t • f t+(1:ℝ) • P t-t • f t) t at h
    rw [hs] at h
    rw [show (fun u=>∫ v in a..u,(u-v) • f v)=(fun u=>u • P u-Q u) from funext he]
    exact h
  refine ⟨contDiff_one_iff_deriv.mpr ⟨fun t=>(hder t).differentiableAt,?_⟩,hder⟩
  rw [show deriv (fun t=>∫ u in a..t,(t-u) • f u)=P from funext fun t=>(hder t).deriv]
  exact (show Differentiable ℝ P from fun t=>(hP t).differentiableAt).continuous

/-- Extend a continuous local forcing by clamping it to a slightly
larger closed interval. Agreement on the interior gives equality
of the displacement and of its derivative at every physical step
time, including both endpoints of that step. -/
theorem current_primitive_extension {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (f : ℝ→V) (s a b t : ℝ) (hsa : s<a) (hab : a≤b) (hbt : b<t)
    (hf : ContinuousOn f (Icc s t)) :
    ∃ g : ℝ→V, ContDiff ℝ 1 g ∧ ∀ u∈Icc a b,
      g u=(∫ v in a..u,(u-v) • f v) ∧
      deriv g u=deriv (fun u=>∫ v in a..u,(u-v) • f v) u := by
  let c := fun u : ℝ=>max s (min u t)
  have hst : s≤t := hsa.le.trans (hab.trans hbt.le)
  have hc : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  have hcm (u : ℝ) : c u∈Icc s t := ⟨le_max_left _ _,max_le hst (min_le_right _ _)⟩
  have hce (u : ℝ) (hu : u∈Icc s t) : c u=u := by
    unfold c
    rw [min_eq_left hu.2,max_eq_right hu.1]
  let f' := f ∘ c
  have hf' : Continuous f' := hf.comp_continuous hc hcm
  let g := fun u=>∫ v in a..u,(u-v) • f' v
  have hgc : ContDiff ℝ 1 g := (current_primitive_c1 f' a hf').1
  have heq (u : ℝ) (hu : u∈Icc s t) : g u=∫ v in a..u,(u-v) • f v := by
    unfold g
    apply intervalIntegral.integral_congr
    intro v hv
    have hv' : v∈Icc s t := by
      rw [Set.uIcc] at hv
      exact ⟨(le_min hsa.le hu.1).trans hv.1,hv.2.trans (max_le (hab.trans hbt.le) hu.2)⟩
    change (u-v) • f' v=(u-v) • f v
    rw [show f' v=f v from congrArg f (hce v hv')]
  refine ⟨g,hgc,?_⟩
  intro u hu
  have hmem : u∈Ioo s t := ⟨hsa.trans_le hu.1,hu.2.trans_lt hbt⟩
  have hloc : g =ᶠ[𝓝 u] (fun u=>∫ v in a..u,(u-v) • f v) := by
    filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with z hz
    exact heq z ⟨hz.1.le,hz.2.le⟩
  exact ⟨heq u ⟨hmem.1.le,hmem.2.le⟩,hloc.deriv_eq⟩

end ChaosF.Proofs
