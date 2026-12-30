module

public import RieszChaos.Setting.Measures
public import RieszChaos.Setting.ProfileDefs
public import RieszChaos.Setting.ParticleFlow

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace RieszChaos.ProofsB

/-- Weighting the initial law by the exponential of the negative path
log-likelihood gives the product law after applying the particle flow. -/
theorem varSup_likelihood_law {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow α S) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    ((initialProductLaw (f 0) N).withDensity
      (fun z => ENNReal.ofReal (Real.exp (-pathLogRatio S f (f 0) t z)))).map
      (S t) = productLaw f t N := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hf.hT]⟩
  have hm0 := (hf.schwartz.contDiff 0 h0).continuous.measurable
  have hmt := (hf.schwartz.contDiff t ht).continuous.measurable
  let d₀ : Config N → ℝ := productDensity (f 0)
  let dₜ : Config N → ℝ := productDensity (f t)
  let w (Z : Config N) := ENNReal.ofReal (Real.exp (-pathLogRatio S f (f 0) t Z))
  have hd₀ : Measurable d₀ :=
    Finset.measurable_prod _ fun i _ => hm0.comp (measurable_pi_apply i)
  have hdₜ : Measurable dₜ :=
    Finset.measurable_prod _ fun i _ => hmt.comp (measurable_pi_apply i)
  have hd₀pos (Z : Config N) : 0 < d₀ Z :=
    Finset.prod_pos fun i _ => hf.positive 0 h0 (Z i)
  have hratio (Z : Config N) :
      Real.exp (-pathLogRatio S f (f 0) t Z) = dₜ (S t Z) / d₀ Z := by
    rw [pathLogRatio, Finset.sum_sub_distrib, neg_sub, Real.exp_sub, Real.exp_sum, Real.exp_sum]
    simp only [Real.exp_log (hf.positive t ht _), Real.exp_log (hf.positive 0 h0 _), d₀, dₜ,
      productDensity]
  have hw : Measurable w := by
    have he : w = fun Z => ENNReal.ofReal (dₜ (S t Z) / d₀ Z) := by
      funext Z
      exact congrArg ENNReal.ofReal (hratio Z)
    rw [he]
    exact ENNReal.measurable_ofReal.comp ((hdₜ.comp (hS.measurable t)).div hd₀)
  have hmul : (fun Z => ENNReal.ofReal (d₀ Z)) * w =
      fun Z => ENNReal.ofReal (dₜ (S t Z)) := by
    funext Z
    change ENNReal.ofReal (d₀ Z) * ENNReal.ofReal (Real.exp (-pathLogRatio S f (f 0) t Z)) = _
    rw [← ENNReal.ofReal_mul (hd₀pos Z).le, hratio, mul_comm (d₀ Z), div_mul_cancel₀ _ (hd₀pos Z).ne']
  change (((initialProductLaw (f 0) N).withDensity w).map (S t)) = productLaw f t N
  have hmeas : Measurable (fun Z => ENNReal.ofReal (d₀ Z)) :=
    ENNReal.measurable_ofReal.comp hd₀
  rw [initialProductLaw_eq_withDensity_productDensity hm0 (fun z => (hf.positive 0 h0 z).le),
    ← withDensity_mul _ hmeas hw, hmul,
    productLaw_eq_withDensity_productDensity hmt (fun z => (hf.positive t ht z).le)]
  have hvol := hS.volume_preserving_global t
  ext1 A hA
  rw [Measure.map_apply hvol.measurable hA, withDensity_apply _ (hvol.measurable hA),
    withDensity_apply _ hA]
  exact hvol.setLIntegral_comp_preimage hA (ENNReal.measurable_ofReal.comp hdₜ)

end RieszChaos.ProofsB
