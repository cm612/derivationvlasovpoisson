module

public import RieszChaos.Information.VariantPowerDefs
public import RieszChaos.Information.PosteriorMeasure

/-! # Densities for both cutoff regimes of the variant particle flow -/

@[expose] public section
namespace RieszChaos
open MeasureTheory
open scoped ENNReal

/-- A measurable nonnegative Lebesgue density exists for the law at every
time, preserving the exact singular-versus-regular split in the flow. -/
theorem variant_particle_density {N : ℕ} {α ρ : ℝ} {χ : ℝ → ℝ}
    {S : ℝ → Config N → Config N} (hS : IsVariantRieszParticleFlow α ρ χ S)
    {fin : Phase → ℝ} (hf : Measurable fin) (hf₀ : ∀ z, 0 ≤ fin z) (t : ℝ) :
    ∃ d : Config N → ℝ, Measurable d ∧ (∀ Z, 0 ≤ d Z) ∧
      particleLaw S fin t = (volume : Measure (Config N)).withDensity
        (fun Z => ENNReal.ofReal (d Z)) := by
  by_cases hρ : ρ = 0
  · subst ρ
    have hS' := isVariantRieszParticleFlow_zero_iff.mp hS
    let V := collisionFreeFlowModification S
    have hV := collisionFreeFlowModification_isRieszParticleFlow hS'
    refine ⟨jointDensity V fin t, ?_, ?_,
      posterior_particleLaw_eq_withDensity_jointDensity_of_flow hS' hf hf₀ t⟩
    · unfold jointDensity
      exact Finset.measurable_prod _ fun i _ => hf.comp
        ((measurable_pi_apply i).comp (hV.measurable (-t)))
    · intro Z
      exact Finset.prod_nonneg fun i _ => hf₀ _
  · have hreg : IsRegularVariantFlow α ρ χ S := by
      simpa [IsVariantRieszParticleFlow, hρ] using hS
    refine ⟨jointDensity S fin t, ?_, ?_, ?_⟩
    · unfold jointDensity
      exact Finset.measurable_prod _ fun i _ => hf.comp
        ((measurable_pi_apply i).comp (hreg.measurable (-t)))
    · intro Z
      exact Finset.prod_nonneg fun i _ => hf₀ _
    · apply particleLaw_eq_withDensity_jointDensity S hf hf₀ t
      · intro Z
        rw [← hreg.flow_add, neg_add_cancel, hreg.zero]
      · intro Z
        rw [← hreg.flow_add, add_neg_cancel, hreg.zero]
      · exact hreg.measurable (-t)
      · exact hreg.volume_preserving t

end RieszChaos
