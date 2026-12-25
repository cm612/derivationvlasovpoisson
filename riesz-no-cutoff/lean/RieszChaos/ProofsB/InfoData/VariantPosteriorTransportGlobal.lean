module

public import RieszChaos.Proofs.PosteriorGlobalDensity
public import RieszChaos.ProofsB.InfoData.VariantPosteriorTransportMeasure

/-! # Posterior estimates for a general Riesz flow

Adapted from the corresponding posterior lemmas in Information and Proofs.
Only the measurable, volume-preserving flow and its inverse are used.
-/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter Matrix Proofs
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder Topology


noncomputable def w1transportFGlobal {ell N k : ℕ} (hk : k ≤ N) (S : ℝ → Config N → Config N)
    (D : ParameterizedLaw ell) (a t : ℝ) (ha : 0 ≤ a)
    (x : Euc ell) (yz : Config k × Config (N-k)) : ENNReal :=
  w1transportFullDensity S D t (toDoubledSubtype a ell ha x) ((configSplitEquiv hk).symm yz)

theorem w1_transport_posteriorP0Log_mod_measurable {ell N : ℕ}
    (a : ℝ) (S : ℝ  →  Config N  →  Config N) (D : ParameterizedLaw ell) (t : ℝ)
    (hS : W1PosteriorMeasureFlow S) (hD : JointMeasurableOnDoubledBox D.f0 a) :
    Measurable (fun p : doubledParameterBox a ell × Config N =>
      posteriorP0Log S D t p.2 p.1) :=
  productLog_joint_measurable D.f0 a hD _ (hS.measurable (-t))

theorem w1_transport_FullDensity_mass {ell N : ℕ} {S : ℝ → Config N → Config N} {D : ParameterizedLaw ell}
    {η : ParameterSpace ell} {t : ℝ} (hS : W1PosteriorMeasureFlow S)
    (hD : IsPositiveProbabilityDensity (D.f0 η)) (hm : Measurable (D.f0 η)) :
    (∫⁻ Z, w1transportFullDensity S D t η Z)=1 := by
  have hprob : IsProbabilityMeasure (oneParticleMeasure (D.f0 η)) :=
    isProbabilityMeasure_oneParticleMeasure_of_density hD
  haveI : IsProbabilityMeasure (initialProductLaw (D.f0 η) N) := isProbabilityMeasure_initialProductLaw hprob
  haveI : IsProbabilityMeasure (particleLaw S (D.f0 η) t) := isProbabilityMeasure_particleLaw inferInstance S t
  have he : particleLaw S (D.f0 η) t = volume.withDensity (w1transportFullDensity S D t η) :=
    w1_transport_particleLaw_density hS hm (fun z => (hD.positive z).le) t
  rw [←setLIntegral_univ,←withDensity_apply _ MeasurableSet.univ,←he,measure_univ]

theorem w1_transport_FullDensity_bad_mass {ell N : ℕ} {S : ℝ → Config N → Config N} {D : ParameterizedLaw ell}
    {η : ParameterSpace ell} {t : ℝ} (hS : W1PosteriorMeasureFlow S)
    (hD : IsPositiveProbabilityDensity (D.f0 η)) (hm : Measurable (D.f0 η))
    (A : Set (Config N)) (hA : MeasurableSet A) :
    (∫⁻ Z in A, w1transportFullDensity S D t η Z)=particleLaw S (D.f0 η) t A := by
  exact (withDensity_apply _ hA).symm.trans (congrArg (fun μ : Measure (Config N) => μ A)
    (w1_transport_particleLaw_density hS hm (fun z => (hD.positive z).le) t).symm)

theorem w1_transport_FGlobal_measurable {ell N k : ℕ} (hk : k ≤ N) (S : ℝ → Config N → Config N)
    (D : ParameterizedLaw ell) (a t : ℝ) (ha : 0 ≤ a)
    (hS : W1PosteriorMeasureFlow S) (hD : JointMeasurableOnDoubledBox D.f0 a) :
    Measurable (Function.uncurry (w1transportFGlobal hk S D a t ha)) := by
  exact (w1_transport_FullDensity_measurable_on_box hS hD).comp
    (((measurable_toDoubledSubtype a ell ha).comp measurable_fst).prodMk
      ((configSplitEquiv hk).symm.measurable.comp measurable_snd))

theorem w1_transport_affinityGlobal_agree {ell N k : ℕ} (hk : k ≤ N) (S : ℝ → Config N → Config N)
    (D : ParameterizedLaw ell) (a t : ℝ) (ha : 0 ≤ a) (x : Euc ell)
    (hx : x∈doubledParameterBox a ell)
    (hS : W1PosteriorMeasureFlow S) (hD : PosteriorDensityAssumptions D a N t) :
    densityAffinity volume (marginalDensity volume (w1transportFGlobal hk S D a t ha) x)
      (posteriorQGlobal D N k a t ha x) = posteriorPointwiseAffinity hk S D t x := by
  have heF : marginalDensity volume (w1transportFGlobal hk S D a t ha) x = w1transportFDensity hk S D t x := by
    funext y
    unfold marginalDensity w1transportFGlobal w1transportFDensity
    rw [toDoubledSubtype_coe_of_mem a ell ha hx]
  have heG : posteriorQGlobal D N k a t ha x=posteriorQDensity D N k t x := by
    unfold posteriorQGlobal
    rw [toDoubledSubtype_coe_of_mem a ell ha hx]
  rw [heF,heG]
  symm
  have hm₀ := density_slice_measurable D.f0 a hD.2.2.1 x hx
  have hm₁ := density_slice_measurable (D.qt N t) a hD.2.2.2.1 x hx
  rw [w1_transport_posteriorPointwiseAffinity_eq_densityIntegral (hk := hk) (t := t) hS (hD.1 x hx) (hD.2.1 x hx) hm₀ hm₁]
  unfold densityAffinity
  apply lintegral_congr_ae
  filter_upwards [w1_transport_FDensity_ae_ne_top (hk := hk) (t := t) hS (hD.1 x hx) hm₀] with y hy
  have hy' := posteriorQDensity_ne_top (D := D) (N := N) (t := t) (η := x) y
  rw [Real.sqrt_eq_rpow,←ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal hy,ENNReal.ofReal_toReal hy',
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]

end RieszChaos.ProofsB
