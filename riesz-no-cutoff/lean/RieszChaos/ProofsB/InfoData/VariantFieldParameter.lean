module

public import RieszChaos.ProofsB.InfoData.VariantFieldFubini
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Differentiating the actual singular Coulomb field in one parameter direction -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Topology

/-- A dominated derivative of the density can pass through the exact,
unregularized Coulomb field. The dominating integrable function may
contain the singular kernel, so no uniform-in-position cutoff bound
is required. -/
theorem w1_variant_field_parameter {α ρ T t η₀ : ℝ} {χ : ℝ→ℝ}
    (hχ : VariantTailCutoff χ) (hα : 1<α) (hρ : 0≤ρ) (ht : t∈fixedTimeInterval T)
    (x : Pos) (g : ℝ → ℝ → Phase → ℝ) (g' : ℝ → Phase → ℝ)
    {U : Set ℝ} (hU : U ∈ 𝓝 η₀) (hg : ∀ η∈U,IsVariantClassicalVlasovOn α ρ χ T (g η))
    (hgm : ∀ η∈U,Measurable (g η t)) (hgp : ∀ η∈U,∀ z,0≤g η t z)
    (hm : Measurable (g' η₀))
    (hderiv : ∀ᵐ p : Phase ∂volume, ∀ η∈U,
      HasDerivAt (fun η' => g η' t p) (g' η p) η)
    (B : Phase → ℝ) (hB : Integrable B)
    (hbound : ∀ᵐ p : Phase ∂volume, ∀ η∈U,
      |g' η p| *‖variantKernel α ρ χ (x-p.1)‖ ≤ B p) :
    HasDerivAt (fun η => variantRieszField α ρ χ (g η) t x)
      (∫ p : Phase,g' η₀ p • variantKernel α ρ χ (x-p.1)) η₀ := by
  let K (p : Phase) := variantKernel α ρ χ (x-p.1)
  let H (η : ℝ) (p : Phase) := g η t p • K p
  let H' (η : ℝ) (p : Phase) := g' η p • K p
  have hKm : Measurable K :=
    (w1_variant_kernel_measurable α ρ χ hχ hα hρ).comp (measurable_const.sub measurable_fst)
  have hη₀ := mem_of_mem_nhds hU
  have hF : ∀ᶠ η in 𝓝 η₀,AEStronglyMeasurable (H η) (volume : Measure Phase) := by
    filter_upwards [hU] with η hη
    exact ((hgm η hη).smul hKm).aestronglyMeasurable
  have hi : Integrable (H η₀) := w1_variant_phase_kernel_integrable hχ hα hρ (hg η₀ hη₀) ht (hgp η₀ hη₀) (hgm η₀ hη₀) x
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
  exact (w1_variant_phase_field_fubini hχ hα hρ (hg η hη) ht (hgp η hη) (hgm η hη) x).symm

end RieszChaos.ProofsB
