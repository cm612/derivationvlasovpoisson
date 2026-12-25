module

public import RieszChaos.ProofsB.InfoGram.ShortFieldParameter

/-! # A normalized family has genuinely centred parameter score -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter Topology
open scoped ENNReal

/-- The zero-mean identity can be differentiated directly from mass
one when the parameter derivative of the density has an integrable
majorant on one common neighborhood. -/
theorem infoGram_parameter_mass_derivative_zero (g g' : ℝ→Phase→ℝ)
    {η₀ : ℝ} {U : Set ℝ} (hU : U∈𝓝 η₀) (hg : Integrable (g η₀))
    (hgm : ∀ η∈U,AEStronglyMeasurable (g η) (volume : Measure Phase))
    (hm : AEStronglyMeasurable (g' η₀) (volume : Measure Phase))
    (hd : ∀ᵐ p : Phase ∂volume,∀ η∈U,HasDerivAt (fun η'=>g η' p) (g' η p) η)
    (B : Phase→ℝ) (hB : Integrable B)
    (hb : ∀ᵐ p : Phase ∂volume,∀ η∈U,‖g' η p‖≤B p)
    (h1 : ∀ η∈U,(∫ p,g η p)=1) :
    (∫ p,g' η₀ p) = 0 := by
  have hmg : ∀ᶠ η in 𝓝 η₀,AEStronglyMeasurable (g η) (volume : Measure Phase) := by
    filter_upwards [hU] with η hη
    exact hgm η hη
  have hD := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hU hmg hg hm hb hB hd).2
  have hZ : HasDerivAt (fun η=>∫ p,g η p) 0 η₀ := by
    refine (hasDerivAt_const η₀ (1:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hU] with η hη
    exact h1 η hη
  exact hD.unique hZ

end RieszChaos.ProofsB
