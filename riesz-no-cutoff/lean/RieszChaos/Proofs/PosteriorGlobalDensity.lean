module
public import RieszChaos.Proofs.PosteriorFixedCube
public import RieszChaos.Proofs.PosteriorProductFit
public import RieszChaos.Proofs.PosteriorDensityMass

@[expose] public section
namespace RieszChaos.Proofs
open MeasureTheory Set Matrix
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder
set_option maxHeartbeats 2000000

noncomputable def posteriorFGlobal {ell N k : ℕ} (hk : k≤N) (S : ℝ→Config N→Config N)
    (D : ParameterizedLaw ell) (a t : ℝ) (ha : 0≤a)
    (x : Euc ell) (yz : Config k × Config (N-k)) : ℝ≥0∞ :=
  posteriorFullDensity S D t (toDoubledSubtype a ell ha x) ((configSplitEquiv hk).symm yz)

noncomputable def posteriorQGlobal {ell : ℕ} (D : ParameterizedLaw ell) (N k : ℕ)
    (a t : ℝ) (ha : 0≤a) (x : Euc ell) (y : Config k) : ℝ≥0∞ :=
  posteriorQDensity D N k t (toDoubledSubtype a ell ha x) y

theorem posteriorFGlobal_measurable {ell N k : ℕ} (hk : k≤N) (S : ℝ→Config N→Config N)
    (D : ParameterizedLaw ell) (a t : ℝ) (ha : 0≤a)
    (hS : IsRieszParticleFlow 2 S) (hD : JointMeasurableOnDoubledBox D.f0 a) :
    Measurable (Function.uncurry (posteriorFGlobal hk S D a t ha)) := by
  exact (posteriorFullDensity_measurable_on_box hS hD).comp
    (((measurable_toDoubledSubtype a ell ha).comp measurable_fst).prodMk
      ((configSplitEquiv hk).symm.measurable.comp measurable_snd))

theorem posteriorQGlobal_measurable {ell : ℕ} (D : ParameterizedLaw ell) (N k : ℕ)
    (a t : ℝ) (ha : 0≤a) (hD : JointMeasurableOnDoubledBox (D.qt N t) a) :
    Measurable (Function.uncurry (posteriorQGlobal D N k a t ha)) :=
  (posteriorQDensity_measurable_on_box hD).comp
    (((measurable_toDoubledSubtype a ell ha).comp measurable_fst).prodMk measurable_snd)

theorem affinityGlobal_agree {ell N k : ℕ} (hk : k≤N) (S : ℝ→Config N→Config N)
    (D : ParameterizedLaw ell) (a t : ℝ) (ha : 0≤a) (x : Euc ell)
    (hx : x∈doubledParameterBox a ell)
    (hS : IsRieszParticleFlow 2 S) (hD : PosteriorDensityAssumptions D a N t) :
    densityAffinity volume (marginalDensity volume (posteriorFGlobal hk S D a t ha) x)
      (posteriorQGlobal D N k a t ha x) = posteriorPointwiseAffinity hk S D t x := by
  have heF : marginalDensity volume (posteriorFGlobal hk S D a t ha) x = posteriorFDensity hk S D t x := by
    funext y
    unfold marginalDensity posteriorFGlobal posteriorFDensity
    rw [toDoubledSubtype_coe_of_mem a ell ha hx]
  have heG : posteriorQGlobal D N k a t ha x=posteriorQDensity D N k t x := by
    unfold posteriorQGlobal
    rw [toDoubledSubtype_coe_of_mem a ell ha hx]
  rw [heF,heG]
  symm
  have hm₀ := density_slice_measurable D.f0 a hD.2.2.1 x hx
  have hm₁ := density_slice_measurable (D.qt N t) a hD.2.2.2.1 x hx
  rw [posteriorPointwiseAffinity_eq_densityIntegral (hk := hk) (t := t) hS (hD.1 x hx) (hD.2.1 x hx) hm₀ hm₁]
  unfold densityAffinity
  apply lintegral_congr_ae
  filter_upwards [posteriorFDensity_ae_ne_top (hk := hk) (t := t) hS (hD.1 x hx) hm₀] with y hy
  have hy' := posteriorQDensity_ne_top (D := D) (N := N) (t := t) (η := x) y
  rw [Real.sqrt_eq_rpow,←ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal hy,ENNReal.ofReal_toReal hy',
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]

theorem retained_section_measurable {ell : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (E : Euc ell → Ω → ℝ) (hE : Measurable (Function.uncurry E)) (r G : ℝ) (o : Euc ell) :
    MeasurableSet {z : Ω | retained E r G o z} := by
  have he := retained_measurable E hE r G
  have hmap : Measurable (fun z : Ω => (o,z)) := measurable_const.prodMk measurable_id
  exact he.preimage hmap

end RieszChaos.Proofs
