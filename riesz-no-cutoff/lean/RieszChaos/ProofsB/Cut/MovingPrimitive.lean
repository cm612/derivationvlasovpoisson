module

public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Filter Set
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Joint regularity of an indefinite integral when only the parameter,
and not the integration variable, has a derivative in the integrand. -/
theorem cut_moving_vector {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] (f : ℝ → E → Y)
    (hc : Continuous (Function.uncurry f)) (hd : ∀ t, Differentiable ℝ (f t))
    (hj : Continuous (fun p : ℝ × E => fderiv ℝ (f p.1) p.2)) :
    let F := fun p : ℝ × E => ∫ t in (0:ℝ)..p.1, f t p.2
    let d := fun p : ℝ × E => (ContinuousLinearMap.toSpanSingleton ℝ (f p.1 p.2)).coprod
      (∫ t in (0:ℝ)..p.1, fderiv ℝ (f t) p.2)
    Continuous d ∧ ∀ p, HasFDerivAt F (d p) p := by
  intro F d
  let U := fun (t : ℝ) (x : E) => ContinuousLinearMap.toSpanSingleton ℝ (f t x)
  let V := fun (t : ℝ) (x : E) => ∫ s in (0:ℝ)..t, fderiv ℝ (f s) x
  have hU : Continuous (Function.uncurry U) :=
    (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := Y)).continuous.comp hc
  have hV : Continuous (Function.uncurry V) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (p : ℝ × E) t => fderiv ℝ (f t) p.2) (a₀ := 0) ?_ continuous_fst
    exact hj.comp (continuous_snd.prodMk continuous_fst.snd)
  refine ⟨(ContinuousLinearMap.coprodEquivL ℝ).continuous.comp (hU.prodMk hV),fun p => ?_⟩
  apply HasStrictFDerivAt.hasFDerivAt
  refine hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (f := fun t x => F (t,x))
    (f₁ := U) (f₂ := V) ?_ ?_ hU.continuousAt hV.continuousAt
  · refine Eventually.of_forall fun v => ?_
    have hw : Continuous (fun t => f t v.2) := hc.comp (continuous_id.prodMk continuous_const)
    exact hasDerivAt_iff_hasFDerivAt.mp (hw.integral_hasStrictDerivAt 0 v.1).hasDerivAt
  · refine Eventually.of_forall fun v => ?_
    refine intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
      (μ := volume) (𝕜 := ℝ) (E := Y) (H := E) (f := fun x t => f t x)
      (x₀ := v.2) (a := 0) (b := v.1) (u := univ) univ_mem ?_ ?_ ?_
    · exact (hc.comp (continuous_snd.prodMk continuous_fst)).continuousOn
    · exact fun t _ => (hd t).differentiableOn
    · exact (hj.comp (continuous_snd.prodMk continuous_fst)).continuousOn

theorem cut_moving_primitive (f : ℝ → E → ℝ)
    (hc : Continuous (Function.uncurry f)) (hd : ∀ t, Differentiable ℝ (f t))
    (hj : Continuous (fun p : ℝ × E => fderiv ℝ (f p.1) p.2)) :
    let F := fun p : ℝ × E => ∫ t in (0:ℝ)..p.1, f t p.2
    let d := fun p : ℝ × E => (ContinuousLinearMap.toSpanSingleton ℝ (f p.1 p.2)).coprod
      (∫ t in (0:ℝ)..p.1, fderiv ℝ (f t) p.2)
    Continuous d ∧ ∀ p, HasFDerivAt F (d p) p :=
  cut_moving_vector f hc hd hj

end RieszChaos.ProofsB
