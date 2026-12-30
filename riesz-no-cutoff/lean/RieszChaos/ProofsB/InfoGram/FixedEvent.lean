module

public import RieszChaos.ProofsB.FixedAffinity
public import RieszChaos.Information.ShortDenseDefs
public import RieszChaos.Information.PosteriorMeasure

/-! # Convert affinity bounds to fixed-data event bounds -/

@[expose] public section
namespace RieszChaos
open MeasureTheory
open scoped ENNReal

/-- On a finite fixed datum the needed density representations follow from
the flow's collision-free modification and the profile regularity. The
likelihood event itself is unchanged by the modification. -/
theorem infoGram_fixed_event {M N : ℕ} {T : ℝ} {x : FixedDatumRaw}
    (hx : IsFiniteFixedDatum M T x) (hN : 1 ≤ N) (choice : FixedQChoice)
    {t : ℝ} (ht : t ∈ fixedTimeInterval T) (b : ℝ) :
    fixedEventProbability N choice (fixedDatumFlows x N) (fixedDatumProfile x) t b ≤
      Real.exp (b/2) * fixedAffinity N choice (fixedDatumFlows x N) (fixedDatumProfile x) t := by
  let S := fixedDatumFlows x N
  let f := fixedDatumProfile x
  let S' := collisionFreeFlowModification S
  have hfin : Measurable (f 0) := by
    change Measurable (fixedDatumProfile x 0)
    rw [hx.initial_eq]
    exact hx.contDiff_initial.continuous.measurable
  have hnn : ∀ z : Phase, 0 ≤ f 0 z := by
    intro z
    change 0 ≤ fixedDatumProfile x 0 z
    rw [hx.initial_eq]
    exact hx.initial_nonneg z
  have hf : Measurable (f t) := (hx.contDiff_time t ht).continuous.measurable
  have he : particleLaw S (f 0) t = particleLaw S' (f 0) t :=
    particleLaw_eq_collisionFreeFlowModification (hx.flows N) hfin t
  have hF : particleLaw S' (f 0) t =
      (volume : Measure (Config N)).withDensity
        (fun Z => ENNReal.ofReal (jointDensity S' (f 0) t Z)) :=
    he.symm.trans (posterior_particleLaw_eq_withDensity_jointDensity_of_flow (hx.flows N) hfin hnn t)
  have hQ := fixedReferenceLaw_eq_withDensity_productDensity choice f N t hf
    (fun z => (hx.positive t ht z).le)
  have hp : ∀ z, 0 < fixedQ choice f N t z := by
    intro z
    cases choice
    · rw [fixedQ_pure]
      exact hx.positive t ht z
    · rw [fixedQ_mixture]
      have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      have hn₁ : (1:ℝ) ≤ N := by exact_mod_cast hN
      have hα : 0 ≤ 1-(N:ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hn₁)
      exact add_pos_of_nonneg_of_pos (mul_nonneg hα (hx.positive t ht z).le)
        (mul_pos (inv_pos.mpr hn) (fixedW_pos z))
  have hqpos : ∀ᵐ Z ∂(volume : Measure (Config N)), 0 < productDensity (fixedQ choice f N t) Z :=
    ae_of_all _ (fun Z => Finset.prod_pos (fun i _ => hp (Z i)))
  letI : IsProbabilityMeasure (particleLaw S' (f 0) t) := he ▸ hx.particleLaw_isProbability_profile N t
  letI : IsProbabilityMeasure (fixedReferenceLaw choice f N t) := hx.referenceLaw_isProbability choice N ht
  have H := fixedEventProbability_le_exp_mul_affinity N choice S' f t b hF hQ hqpos
    (measurable_productDensity (measurable_fixedQ choice hf))
  change fixedEventProbability N choice S f t b ≤ Real.exp (b/2) * fixedAffinity N choice S f t
  unfold fixedEventProbability fixedLogLikelihood fixedAffinity at *
  rwa [he]

end RieszChaos
