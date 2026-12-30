module

public import RieszChaos.Setting.ProfileDefs
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace RieszChaos.ProofsB

open Filter MeasureTheory Set
open scoped Topology Interval

/-- Integration over a fixed time interval preserves phase-space \(C^1\)
regularity when the slice derivatives are uniformly bounded. -/
theorem varSup_param_deriv (H : ℝ → Phase → ℝ) {u v B : ℝ}
    (huv : u ≤ v)
    (hc : ContinuousOn (Function.uncurry H) (Icc u v ×ˢ (univ : Set Phase)))
    (hcd : ∀ t ∈ Icc u v, ContDiff ℝ 1 (H t)) (hB : 0 ≤ B)
    (hb : ∀ t ∈ Icc u v, ∀ z, ‖fderiv ℝ (H t) z‖ ≤ B) :
    let G := fun z => ∫ r in u..v, H r z
    ContDiff ℝ 1 G ∧ ∀ z, ‖fderiv ℝ G z‖ ≤ B * (v - u) := by
  intro G
  let τ (r : ℝ) := max u (min r v)
  have hτ : Continuous τ := continuous_const.max (continuous_id.min continuous_const)
  have hτmem (r : ℝ) : τ r ∈ Icc u v :=
    ⟨le_max_left _ _, max_le huv (min_le_right _ _)⟩
  have hτeq {r : ℝ} (hr : r ∈ Icc u v) : τ r = r := by
    simp only [τ, min_eq_left hr.2, max_eq_right hr.1]
  let h (r : ℝ) := H (τ r)
  have hh : Continuous (Function.uncurry h) :=
    hc.comp_continuous ((hτ.comp continuous_fst).prodMk continuous_snd)
      (fun p => ⟨hτmem p.1, mem_univ _⟩)
  have hGe : G = fun z => ∫ r in u..v, h r z := by
    funext z
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le huv]
    intro r hr
    exact congrArg (fun t => H t z) (hτeq hr).symm
  rw [hGe]
  let d (r : ℝ) (z : Phase) := fderiv ℝ (h r) z
  have hslice (r : ℝ) : ContDiff ℝ 1 (h r) := hcd (τ r) (hτmem r)
  have hbound (r : ℝ) (z : Phase) : ‖d r z‖ ≤ B := hb (τ r) (hτmem r) z
  have hvcont (z : Phase) : Continuous (fun r => h r z) :=
    hh.comp (continuous_id.prodMk continuous_const)
  have hdm : Measurable (Function.uncurry d) :=
    measurable_fderiv_with_param (𝕜 := ℝ) hh
  have hdmz (z : Phase) : Measurable (fun r => d r z) :=
    hdm.comp (show Measurable (fun r : ℝ => (r,z)) from measurable_id.prodMk measurable_const)
  have hder (z : Phase) : HasFDerivAt (fun w => ∫ r in u..v, h r w)
      (∫ r in u..v, d r z) z := by
    refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ := volume) (𝕜 := ℝ) (F := fun x r => h r x) (F' := fun x r => d r x)
      (a := u) (b := v) (x₀ := z) (s := (univ : Set Phase)) (bound := fun _ => B)
      univ_mem ?_ ((hvcont z).intervalIntegrable u v) (hdmz z).aestronglyMeasurable
      ?_ intervalIntegrable_const ?_
    · exact Eventually.of_forall fun w => (hvcont w).aestronglyMeasurable
    · exact Eventually.of_forall fun r _ w _ => hbound r w
    · exact Eventually.of_forall fun r _ w _ =>
        ((hslice r).differentiable one_ne_zero w).hasFDerivAt
  have hder_eq : fderiv ℝ (fun w => ∫ r in u..v, h r w) =
      fun z => ∫ r in u..v, d r z := funext fun z => (hder z).fderiv
  have hdcont : Continuous (fun z => ∫ r in u..v, d r z) := by
    refine intervalIntegral.continuous_of_dominated_interval
      (μ := volume) (F := fun x r => d r x) (a := u) (b := v)
      (bound := fun _ => B) ?_ ?_ intervalIntegrable_const ?_
    · exact fun z => (hdmz z).aestronglyMeasurable
    · exact fun z => Eventually.of_forall fun r _ => hbound r z
    · exact Eventually.of_forall fun r _ => (hslice r).continuous_fderiv (by simp)
  constructor
  · rw [contDiff_one_iff_fderiv, hder_eq]
    exact ⟨fun z => (hder z).differentiableAt, hdcont⟩
  · rw [hder_eq]
    intro z
    simpa only [abs_of_nonneg (sub_nonneg.mpr huv)] using
      intervalIntegral.norm_integral_le_of_norm_le_const (fun r _ => hbound r z :
        ∀ r ∈ Ι u v, ‖d r z‖ ≤ B)

end RieszChaos.ProofsB
