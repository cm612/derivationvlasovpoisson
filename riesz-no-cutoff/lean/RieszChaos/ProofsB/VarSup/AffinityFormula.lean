module

public import RieszChaos.ProofsB.VarSup.TensorDist
public import RieszChaos.ProofsB.VarSup.Domination

/-! # Bochner affinity for transported particle densities -/

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped ENNReal

/-- Transport preserves strict positivity and unit mass of the joint density. -/
theorem varSup_joint_prob {α : ℝ} {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow α S) {f : Phase → ℝ}
    (hf : IsPositiveProbabilityDensity f) (hmf : Measurable f) (t : ℝ) :
    (∀ Z, 0 < jointDensity S f t Z) ∧
      Integrable (jointDensity S f t) ∧ (∫ Z, jointDensity S f t Z) = 1 := by
  obtain ⟨hpos, hInt, hone⟩ := varSup_product_prob N hf hmf
  have hp := hS.volume_preserving_global (-t)
  have hmap : Integrable (productDensity (N := N) f)
      (Measure.map (S (-t)) volume) := hp.map_eq.symm ▸ hInt
  refine ⟨fun Z => hpos (S (-t) Z), hmap.comp_aemeasurable hp.measurable.aemeasurable, ?_⟩
  change (∫ Z, productDensity f (S (-t) Z)) = 1
  rw [← integral_map hp.measurable.aemeasurable hmap.aestronglyMeasurable, hp.map_eq, hone]

/-- The affinity between the transported law and a product reference is the integral of
the geometric mean of their Lebesgue densities. -/
theorem varSup_affinity_formula {α : ℝ} {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow α S) {f q : Phase → ℝ}
    (hf : IsPositiveProbabilityDensity f) (hq : IsPositiveProbabilityDensity q)
    (hmf : Measurable f) (hmq : Measurable q) (t : ℝ) :
    (measureAffinity (particleLaw S f t) (initialProductLaw q N)).toReal =
      ∫ Z : Config N, Real.sqrt (jointDensity S f t Z * productDensity q Z) := by
  let V : Measure (Config N) := volume
  let S' := collisionFreeFlowModification S
  let F (Z : Config N) := ENNReal.ofReal (jointDensity S' f t Z)
  let Q (Z : Config N) := ENNReal.ofReal (productDensity q Z)
  have hF : particleLaw S f t = V.withDensity F :=
    posterior_particleLaw_eq_withDensity_jointDensity_of_flow hS hmf (fun z => (hf.positive z).le) t
  have hQ : initialProductLaw q N = V.withDensity Q := by
    rw [initialProductLaw, productMeasure_eq_withDensity hmq]
    congr 1
    funext Z
    exact (ENNReal.ofReal_prod_of_nonneg fun i _ => (hq.positive (Z i)).le).symm
  have hFmeas : Measurable F := by
    unfold F S' jointDensity
    exact (Finset.measurable_prod _ fun j _ => hmf.comp
      ((measurable_pi_apply j).comp
        (measurable_collisionFreeFlowModification S (-t) (hS.measurable (-t))))).ennreal_ofReal
  have hPmeas : Measurable (productDensity (N := N) q) := by
    unfold productDensity
    exact Finset.measurable_prod _ fun j _ => hmq.comp (measurable_pi_apply j)
  have hQmeas : Measurable Q := hPmeas.ennreal_ofReal
  let : SigmaFinite V := sigmaFinite_volume_config N
  have hGmeas : Measurable (fun Z : Config N => jointDensity S f t Z) := by
    unfold jointDensity
    exact Finset.measurable_prod _ fun j _ =>
      hmf.comp ((measurable_pi_apply j).comp (hS.measurable (-t)))
  rw [hF, hQ, measureAffinity_withDensity V hFmeas hQmeas
    (ae_of_all _ fun _ => ENNReal.ofReal_ne_top) (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)]
  rw [integral_eq_lintegral_of_nonneg_ae
    (f := fun Z : Config N => Real.sqrt (jointDensity S f t Z * productDensity q Z))
    (ae_of_all _ fun Z => Real.sqrt_nonneg _)
    (Real.continuous_sqrt.measurable.comp (hGmeas.mul hPmeas)).aestronglyMeasurable]
  congr 1
  apply lintegral_congr_ae
  have ha : ∀ᵐ Z ∂V, Z ∉ collisionSet N := by
    rw [ae_iff]
    simp only [not_not]
    change (volume : Measure (Config N)) (collisionSet N) = 0
    exact volume_collisionSet_eq_zero N
  filter_upwards [ha] with Z hZ
  have hEq : jointDensity S' f t Z = jointDensity S f t Z := by
    unfold jointDensity S'
    rw [collisionFreeFlowModification_agree S (-t) hZ]
  have hpos : 0 ≤ jointDensity S f t Z := by
    unfold jointDensity
    exact Finset.prod_nonneg fun _ _ => (hf.positive _).le
  have hqpos : 0 ≤ productDensity q Z := by
    unfold productDensity
    exact Finset.prod_nonneg fun _ _ => (hq.positive _).le
  simp only [F, Q, hEq, ENNReal.toReal_ofReal hpos, ENNReal.toReal_ofReal hqpos]

end RieszChaos.ProofsB
