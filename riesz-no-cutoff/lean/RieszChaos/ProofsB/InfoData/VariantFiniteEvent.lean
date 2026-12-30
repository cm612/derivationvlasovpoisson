module
public import RieszChaos.Information.VariantPowerDefs
public import RieszChaos.Information.PosteriorMeasure
public import RieszChaos.ProofsB.FixedAffinity

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The likelihood-to-affinity comparison applies to both variant
flow regimes, including positive cutoff trajectories through collision
configurations and the singular flow's collision-free modification. -/
theorem w1_variant_event_affinity {M N : ℕ} {T : ℝ} {α ρ : ℕ→ℝ} {χ : ℝ→ℝ}
    {x : VariantDatumRaw} (hx : IsFiniteVariantDatum M T α ρ χ x)
    (hN : 2≤N) (choice : FixedQChoice) {t : ℝ} (ht : t∈fixedTimeInterval T) (b : ℝ) :
    variantDatumEventProbability x N choice t b≤
      Real.exp (b/2)*variantDatumAffinity x N choice t := by
  let S := variantDatumFlows x N
  let f := variantDatumProfile x N
  classical
  let S' := if ρ N=0 then collisionFreeFlowModification S else S
  have hfin : Measurable (f 0) := by
    change Measurable (variantDatumProfile x N 0)
    rw [hx.initial_eq N hN]
    exact hx.contDiff_initial.continuous.measurable
  have hnn : ∀ z,0≤f 0 z := by
    intro z
    change 0≤variantDatumProfile x N 0 z
    rw [hx.initial_eq N hN]
    exact hx.initial_nonneg z
  have hf : Measurable (f t) := (hx.contDiff_time N hN t ht).continuous.measurable
  have he : particleLaw S (f 0) t=particleLaw S' (f 0) t := by
    by_cases hρ : ρ N=0
    · have hS : IsRieszParticleFlow (α N) S := by
        have hS := hx.flows N hN
        rwa [hρ,isVariantRieszParticleFlow_zero_iff] at hS
      simpa [S',hρ] using particleLaw_eq_collisionFreeFlowModification hS hfin t
    · simp [S',hρ]
  have hF : particleLaw S' (f 0) t=
      (volume : Measure (Config N)).withDensity (fun Z=>ENNReal.ofReal (jointDensity S' (f 0) t Z)) := by
    by_cases hρ : ρ N=0
    · have hS : IsRieszParticleFlow (α N) S := by
        have hS := hx.flows N hN
        rwa [hρ,isVariantRieszParticleFlow_zero_iff] at hS
      rw [←he]
      simpa [S',hρ] using posterior_particleLaw_eq_withDensity_jointDensity_of_flow hS hfin hnn t
    · have hS : IsRegularVariantFlow (α N) (ρ N) χ S := by
        simpa [IsVariantRieszParticleFlow,hρ] using hx.flows N hN
      have hl (Z : Config N) : S (-t) (S t Z)=Z := by
        rw [←hS.flow_add,neg_add_cancel,hS.zero]
      have hr (Z : Config N) : S t (S (-t) Z)=Z := by
        rw [←hS.flow_add,add_neg_cancel,hS.zero]
      simpa [S',hρ] using particleLaw_eq_withDensity_jointDensity S hfin hnn t hl hr
        (hS.measurable (-t)) (hS.volume_preserving t)
  have hQ := fixedReferenceLaw_eq_withDensity_productDensity choice f N t hf
    (fun z=>(hx.positive N hN t ht z).le)
  have hp (z : Phase) : 0<fixedQ choice f N t z := by
    cases choice with
    | pure => exact hx.positive N hN t ht z
    | mixture =>
      rw [fixedQ_mixture]
      have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
      exact add_pos_of_nonneg_of_pos (mul_nonneg (one_sub_inv_nat_nonneg N) (hx.positive N hN t ht z).le)
        (mul_pos (inv_pos.mpr hn) (fixedW_pos z))
  have hqpos : ∀ᵐ Z ∂(volume : Measure (Config N)),0<productDensity (fixedQ choice f N t) Z :=
    ae_of_all _ fun Z=>Finset.prod_pos fun i _=>hp (Z i)
  have hprob : IsProbabilityMeasure (particleLaw S (f 0) t) := by
    change IsProbabilityMeasure (particleLaw (variantDatumFlows x N) (variantDatumProfile x N 0) t)
    rw [hx.initial_eq N hN]
    exact hx.particleLaw_isProbability N t
  haveI : IsProbabilityMeasure (particleLaw S' (f 0) t) := he ▸ hprob
  haveI : IsProbabilityMeasure (fixedReferenceLaw choice f N t) := hx.referenceLaw_isProbability choice hN ht
  have h := fixedEventProbability_le_exp_mul_affinity N choice S' f t b hF hQ hqpos
    (measurable_productDensity (measurable_fixedQ choice hf))
  change fixedEventProbability N choice S f t b≤Real.exp (b/2)*fixedAffinity N choice S f t
  unfold fixedEventProbability fixedLogLikelihood fixedAffinity at *
  rwa [he]

/-- Exact last step of the finite-power variant: uniform polynomial
affinity of exponent 3P/2 implies the frozen event supremum result. -/
theorem w1_variant_finite_of_uniform_affinity {M : ℕ} {P : ℝ}
    {α ρ : ℕ→ℝ} {χ : ℝ→ℝ}
    (hA : ∃ (T C : ℝ) (x : VariantDatumRaw) (N₀ : ℕ),0<C ∧
      IsFiniteVariantDatum M T α ρ χ x ∧ 2≤N₀ ∧
      ∀ N≥N₀,∀ choice : FixedQChoice,∀ t∈fixedMidTimeInterval T,
        variantDatumAffinity x N choice t≤C*(N:ℝ)^(-(3*P/2))) :
    ∃ (T C : ℝ) (x : VariantDatumRaw) (N₀ : ℕ),
      0<C ∧ IsFiniteVariantDatum M T α ρ χ x ∧ 2≤N₀ ∧
      ∀ N≥N₀,∀ choice : FixedQChoice,
        variantDatumEventSupProbability x T N choice (P*Real.log (N:ℝ))≤C*(N:ℝ)^(-P) := by
  obtain ⟨T,C,x,N₀,hC,hx,hN₀,H⟩ := hA
  refine ⟨T,C,x,N₀,hC,hx,hN₀,?_⟩
  intro N hN choice
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  unfold variantDatumEventSupProbability fixedEventSupProbability
  obtain ⟨u,hu⟩ := fixedMidTimeInterval_nonempty hx.hT.le
  refine csSup_le ⟨_,⟨⟨u,hu⟩,rfl⟩⟩ ?_
  rintro y ⟨t,rfl⟩
  have ht := fixedMidTimeInterval_subset_timeInterval hx.hT.le t.2
  change variantDatumEventProbability x N choice t (P*Real.log (N:ℝ))≤_
  refine ((w1_variant_event_affinity hx (by omega) choice ht _).trans
    (mul_le_mul_of_nonneg_left (H N hN choice t.1 t.2) (Real.exp_pos _).le)).trans_eq ?_
  rw [show P*Real.log (N:ℝ)/2=Real.log N*(P/2) by ring,←Real.rpow_def_of_pos hn]
  rw [mul_comm ((N:ℝ)^(P/2)),mul_assoc,←Real.rpow_add hn]
  congr 2
  ring

end RieszChaos.ProofsB
