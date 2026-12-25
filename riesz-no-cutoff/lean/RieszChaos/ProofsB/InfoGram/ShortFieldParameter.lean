module

public import RieszChaos.ProofsB.M3SoftCentring
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Differentiating the actual singular Coulomb field in one parameter direction -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Topology

/-- A dominated derivative of the density can pass through the exact,
unregularized Coulomb field. The dominating integrable function may
contain the singular kernel, so no uniform-in-position cutoff bound
is required. -/
theorem infoGram_short_field_parameter {T t η₀ : ℝ} (ht : t∈softTimeInterval T)
    (x : Pos) (g : ℝ → ℝ → Phase → ℝ) (g' : ℝ → Phase → ℝ)
    {U : Set ℝ} (hU : U ∈ 𝓝 η₀) (hg : ∀ η∈U,SoftProfileCoulomb T (g η))
    (hm : Measurable (g' η₀))
    (hderiv : ∀ᵐ p : Phase ∂volume, ∀ η∈U,
      HasDerivAt (fun η' => g η' t p) (g' η p) η)
    (B : Phase → ℝ) (hB : Integrable B)
    (hbound : ∀ᵐ p : Phase ∂volume, ∀ η∈U,
      |g' η p| *‖rieszKernel 2 (x-p.1)‖ ≤ B p) :
    HasDerivAt (fun η => rieszField 2 (g η) t x)
      (∫ p : Phase,g' η₀ p • rieszKernel 2 (x-p.1)) η₀ := by
  let K (p : Phase) := rieszKernel 2 (x-p.1)
  let H (η : ℝ) (p : Phase) := g η t p • K p
  let H' (η : ℝ) (p : Phase) := g' η p • K p
  have hKm : Measurable K :=
    (measurable_rieszKernel 2).comp (measurable_const.sub measurable_fst)
  have hη₀ := mem_of_mem_nhds hU
  have hF : ∀ᶠ η in 𝓝 η₀,AEStronglyMeasurable (H η) (volume : Measure Phase) := by
    filter_upwards [hU] with η hη
    exact (((hg η hη).regularity.slice_contDiff t ht).continuous.measurable.smul hKm).aestronglyMeasurable
  have hi : Integrable (H η₀) := soft_phase_riesz_kernel_integrable (hg η₀ hη₀) ht x
  have hD : ∀ᵐ p : Phase ∂volume, ∀ η∈U,HasDerivAt (fun a => H a p) (H' η p) η :=
    hderiv.mono fun p hp η hη=>(hp η hη).smul_const (K p)
  have hb : ∀ᵐ p : Phase ∂volume, ∀ η∈U,‖H' η p‖≤B p := by
    filter_upwards [hbound] with p hp
    intro η hη
    simpa only [H',K,norm_smul,Real.norm_eq_abs] using hp η hη
  have Hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hU hF hi
    (hm.smul hKm).aestronglyMeasurable hb hB hD).2
  refine Hdiff.congr_of_eventuallyEq ?_
  filter_upwards [hU] with η hη
  exact (soft_phase_fubini_riesz_field (hg η hη) ht x).symm

end RieszChaos.ProofsB
