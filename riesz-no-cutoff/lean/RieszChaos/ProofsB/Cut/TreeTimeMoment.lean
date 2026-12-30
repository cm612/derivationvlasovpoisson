module

public import RieszChaos.ProofsB.Cut.TreeJoint
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter
open scoped ENNReal

/-- Independent time integration multiplies each retained edge cost by the
length of its own interval. Nonnegative kernels only require joint
measurability, so no fixed-offset Bochner integrability assumption enters. -/
theorem cut_tree_time_moment {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [SFinite μ] {h : ℝ} (hh : 0 ≤ h)
    (F : ι → ℝ → Ω → ℝ≥0∞) (hm : ∀ i, Measurable (Function.uncurry (F i)))
    {C : ℝ≥0∞} (hbound : ∀ u : ι → ℝ, (∀ i, u i ∈ Ioc 0 h) →
      (∫⁻ z, ∏ i, F i (u i) z ∂μ) ≤ C) :
    ∫⁻ z, (∏ i, ∫⁻ t in Ioc 0 h, F i t z) ∂μ ≤ C * ENNReal.ofReal h ^ Fintype.card ι := by
  classical
  let ρ := volume.restrict (Ioc (0:ℝ) h)
  let ν := Measure.pi (fun _ : ι => ρ)
  let Q := fun q : Ω × (ι → ℝ) => ∏ i, F i (q.2 i) q.1
  have hQ : Measurable Q := Finset.measurable_fun_prod _ fun i _ => by
    exact (hm i).comp (f := fun q : Ω × (ι → ℝ) => (q.2 i,q.1))
      (((measurable_pi_apply i).comp measurable_snd).prodMk measurable_fst)
  have hu : ∀ᵐ u ∂ν, ∀ i, u i ∈ Ioc 0 h := by
    refine eventually_all.mpr fun i => ?_
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : ι => ρ) (i := i)).eventually
      (ae_restrict_mem measurableSet_Ioc)
  have he (z : Ω) : (∏ i, ∫⁻ t in Ioc 0 h, F i t z) = ∫⁻ u, Q (z,u) ∂ν :=
    (cut_lintegral_pi_prod (fun _ : ι => ρ) (fun i t => F i t z)
      (fun i => (hm i).comp (measurable_id.prodMk measurable_const))).symm
  calc
    _ = ∫⁻ z, ∫⁻ u, Q (z,u) ∂ν ∂μ := lintegral_congr he
    _ = ∫⁻ u, ∫⁻ z, Q (z,u) ∂μ ∂ν := lintegral_lintegral_swap hQ.aemeasurable
    _ ≤ ∫⁻ _ : (ι → ℝ), C ∂ν := lintegral_mono_ae (hu.mono hbound)
    _ = _ := by
      simp [ν,ρ,Measure.pi_univ,Real.volume_Ioc,max_eq_left hh]

end RieszChaos.ProofsB
