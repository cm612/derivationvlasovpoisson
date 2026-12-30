module

public import RieszChaos.ProofsB.SoftReverse.SdyDefs
public import RieszChaos.Setting.Measures
public import RieszChaos.Soft.Setup

/-! # The density of the regularised particle law with respect to the product law (prefix `sdva_`, item (4))

`sdvaRho S g t₀ Z = exp (pathLogRatio S g (g 0) t₀ (S (-t₀) Z))` is the density of
`particleLaw S (g 0) t₀` with respect to `productLaw g t₀ N`.  The proof uses only the
volume preservation and the flow identities of `IsRegularisedParticleFlow`, and the positivity of
the profile from `SdyData`. -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos

/-- The density `ρ(Z) = exp(pathLogRatio S g (g 0) t₀ (S (-t₀) Z))` (item (4)). -/
noncomputable def sdvaRho {N : ℕ} (S : ℝ → Config N → Config N) (g : ℝ → Phase → ℝ) (t₀ : ℝ)
    (Z : Config N) : ℝ :=
  Real.exp (pathLogRatio S g (g 0) t₀ (S (-t₀) Z))

/-- The inverse-flow identity `S t (S (-t) Z) = Z` of `IsRegularisedParticleFlow`. -/
lemma sdva_right {χ : ℝ → ℝ} {d : ℝ} {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRegularisedParticleFlow χ d S) (t : ℝ) (Z : Config N) :
    S t (S (-t) Z) = Z := by
  have h := hS.flow_add t (-t) Z
  rw [add_neg_cancel, hS.zero] at h
  exact h.symm

/-- The inverse-flow identity `S (-t) (S t Z) = Z`. -/
lemma sdva_left {χ : ℝ → ℝ} {d : ℝ} {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRegularisedParticleFlow χ d S) (t : ℝ) (Z : Config N) :
    S (-t) (S t Z) = Z := by
  have h := hS.flow_add (-t) t Z
  rw [neg_add_cancel, hS.zero] at h
  exact h.symm

/-- The exponential of the path log-ratio against the product density. -/
lemma sdva_exp_pathLog {N : ℕ} (S : ℝ → Config N → Config N) (f : ℝ → Phase → ℝ) (fin : Phase → ℝ)
    (t : ℝ) (Z0 Z : Config N) (hfin : ∀ z, 0 < fin z) (hf : ∀ z, 0 < f t z) (hZ : S t Z0 = Z) :
    Real.exp (pathLogRatio S f fin t Z0) * ∏ i, f t (Z i) = ∏ i, fin (Z0 i) := by
  unfold pathLogRatio
  rw [Real.exp_sum, ← hZ]
  have hq : ∀ i : Fin N, Real.exp (Real.log (fin (Z0 i)) - Real.log (f t ((S t Z0) i)))
      = fin (Z0 i) / f t ((S t Z0) i) := fun i => by
    rw [Real.exp_sub, Real.exp_log (hfin _), Real.exp_log (hf _)]
  rw [Finset.prod_congr rfl (fun i _ => hq i), Finset.prod_div_distrib]
  rw [div_mul_cancel₀]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => (hf _).ne'

/-- Measurability of `ρ`, given measurability of the profile at the two times. -/
lemma sdva_measurable {χ : ℝ → ℝ} {d : ℝ} {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRegularisedParticleFlow χ d S) (g : ℝ → Phase → ℝ) (t₀ : ℝ)
    (hg0 : Measurable (g 0)) (hgt : Measurable (g t₀)) :
    Measurable (sdvaRho S g t₀) := by
  unfold sdvaRho pathLogRatio
  refine Measurable.exp ?_
  refine Finset.measurable_sum _ fun i _ => Measurable.sub ?_ ?_
  · exact (hg0.comp ((measurable_pi_apply i).comp (hS.measurable (-t₀)))).log
  · exact (hgt.comp ((measurable_pi_apply i).comp
      ((hS.measurable t₀).comp (hS.measurable (-t₀))))).log

/-- **Item (4).**  For `t₀ ∈ [0,T]` and the regularised particle flow `S` at scale `d`, the density
`ρ = sdvaRho S g t₀` is measurable, nonnegative, has integral one against `productLaw g t₀ N`, and
`particleLaw S (g 0) t₀ = (productLaw g t₀ N).withDensity ρ`. -/
theorem sdva_density {C d T t₀ : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {N : ℕ} {S : ℝ → Config N → Config N}
    (hD : SdyData C d T χ g Φ) (hS : IsRegularisedParticleFlow χ d S)
    (ht₀ : t₀ ∈ softTimeInterval T) :
    Measurable (sdvaRho S g t₀) ∧ (∀ Z, 0 ≤ sdvaRho S g t₀ Z) ∧
      ∫ Z, sdvaRho S g t₀ Z ∂(productLaw g t₀ N) = 1 ∧
      particleLaw S (g 0) t₀ =
        (productLaw g t₀ N).withDensity (fun Z => ENNReal.ofReal (sdvaRho S g t₀ Z)) := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, hD.T_pos.le⟩
  have hpos0 : ∀ z, 0 < g 0 z := fun z => hD.pos 0 h0 z
  have hpost : ∀ z, 0 < g t₀ z := fun z => hD.pos t₀ ht₀ z
  have hcont0 : Continuous (g 0) := (hD.regularity.slice_contDiff 0 h0).continuous
  have hcontt : Continuous (g t₀) := (hD.regularity.slice_contDiff t₀ ht₀).continuous
  have hP0 : IsProbabilityMeasure (oneParticleMeasure (g 0)) := hD.prob 0 h0
  have hPt : IsProbabilityMeasure (oneParticleMeasure (g t₀)) := hD.prob t₀ ht₀
  -- density of the product law and of the particle law
  have hprod : productLaw g t₀ N =
      (volume : Measure (Config N)).withDensity (fun Z => ∏ i, ENNReal.ofReal (g t₀ (Z i))) :=
    productLaw_eq_withDensity hcontt.measurable
  have hjoint := particleLaw_eq_withDensity_jointDensity S (fin := g 0) hcont0.measurable
    (fun z => (hpos0 z).le) t₀ (sdva_left hS t₀) (sdva_right hS t₀)
    (hS.measurable (-t₀)) (hS.volume_preserving t₀)
  -- pointwise identity: ρ * (product density at time t₀) = joint density
  have hkey : ∀ Z : Config N, sdvaRho S g t₀ Z * ∏ i, g t₀ (Z i) = jointDensity S (g 0) t₀ Z := by
    intro Z
    have := sdva_exp_pathLog S g (g 0) t₀ (S (-t₀) Z) Z (fun z => hpos0 z) (fun z => hpost z)
      (sdva_right hS t₀ Z)
    unfold sdvaRho jointDensity
    exact this
  have hρnn : ∀ Z, 0 ≤ sdvaRho S g t₀ Z := fun Z => (Real.exp_pos _).le
  have hmeasrho := sdva_measurable hS g t₀ hcont0.measurable hcontt.measurable
  have hfm : Measurable (fun Z : Config N => ∏ i, ENNReal.ofReal (g t₀ (Z i))) :=
    Finset.measurable_prod _ fun i _ =>
      ENNReal.measurable_ofReal.comp (hcontt.measurable.comp (measurable_pi_apply i))
  have hgm : Measurable (fun Z : Config N => ENNReal.ofReal (sdvaRho S g t₀ Z)) :=
    ENNReal.measurable_ofReal.comp hmeasrho
  have hdens : particleLaw S (g 0) t₀ =
      (productLaw g t₀ N).withDensity (fun Z => ENNReal.ofReal (sdvaRho S g t₀ Z)) := by
    rw [hjoint, hprod, ← withDensity_mul _ hfm hgm]
    congr 1
    funext Z
    simp only [Pi.mul_apply]
    rw [← hkey Z, ENNReal.ofReal_mul (hρnn Z),
      ENNReal.ofReal_prod_of_nonneg (fun i _ => (hpost (Z i)).le), mul_comm]
  have hu : particleLaw S (g 0) t₀ Set.univ = 1 := by
    have := isProbabilityMeasure_particleLaw (isProbabilityMeasure_initialProductLaw hP0) S t₀
    exact measure_univ
  have hlint : ∫⁻ Z, ENNReal.ofReal (sdvaRho S g t₀ Z) ∂(productLaw g t₀ N) = 1 := by
    have h1 := congrArg (fun μ : Measure (Config N) => μ Set.univ) hdens
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hu] at h1
    exact h1.symm
  have hint : ∫ Z, sdvaRho S g t₀ Z ∂(productLaw g t₀ N) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hρnn) hmeasrho.aestronglyMeasurable,
      hlint, ENNReal.toReal_one]
  exact ⟨hmeasrho, hρnn, hint, hdens⟩

end RieszChaos.ProofsB
