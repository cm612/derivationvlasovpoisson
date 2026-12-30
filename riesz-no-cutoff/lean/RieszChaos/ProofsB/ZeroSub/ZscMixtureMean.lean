module

public import RieszChaos.ProofsB.ZeroSub.ZscRecenterCost

/-! # Bounded reference-centered tests have mixture means of order eta -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace RieszChaos.ProofsB

theorem zsc_mixture_mean {u v a : Phase → ℝ} (hu : ZerProbDens u) (hv : ZerProbDens v)
    (hum : Measurable u) (hvm : Measurable v) (ham : Measurable a)
    {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1)
    {C : ℝ} (hC : ∀ z, |a z| ≤ C) (hcent : (∫ z, a z ∂oneParticleMeasure u) = 0) :
    |∫ z, a z ∂oneParticleMeasure (fun x => (1-η)*u x + η*v x)| ≤ C*η := by
  have _ : IsProbabilityMeasure (oneParticleMeasure u) := zer_oneParticle_isProb u hu
  have _ : IsProbabilityMeasure (oneParticleMeasure v) := zer_oneParticle_isProb v hv
  have hC₀ : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have he : oneParticleMeasure (fun x => (1-η)*u x + η*v x) =
      ENNReal.ofReal (1-η) • oneParticleMeasure u + ENNReal.ofReal η • oneParticleMeasure v := by
    have hfun : (fun z => ENNReal.ofReal ((1-η)*u z + η*v z)) =
        ENNReal.ofReal (1-η) • (fun z => ENNReal.ofReal (u z)) +
          ENNReal.ofReal η • (fun z => ENNReal.ofReal (v z)) := by
      funext z
      have hu₀ := sub_nonneg.mpr hη₁
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [ENNReal.ofReal_add (mul_nonneg hu₀ (hu.1 z)) (mul_nonneg hη₀ (hv.1 z)),
        ENNReal.ofReal_mul hu₀, ENNReal.ofReal_mul hη₀]
    simp only [oneParticleMeasure]
    rw [hfun, withDensity_add_left (hum.ennreal_ofReal.const_smul _),
      withDensity_smul _ hum.ennreal_ofReal, withDensity_smul _ hvm.ennreal_ofReal]
  have hi : Integrable a (oneParticleMeasure u) :=
    Integrable.of_bound ham.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hC z)
  have hj : Integrable a (oneParticleMeasure v) :=
    Integrable.of_bound ham.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hC z)
  rw [he, integral_add_measure (hi.smul_measure ENNReal.ofReal_ne_top)
    (hj.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hη₀, hcent, smul_zero, zero_add, smul_eq_mul, abs_mul, abs_of_nonneg hη₀]
  rw [mul_comm C]
  apply mul_le_mul_of_nonneg_left _ hη₀
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm a).trans (by
    have h := integral_mono_of_nonneg (μ := oneParticleMeasure v) (Filter.Eventually.of_forall fun z => norm_nonneg (a z))
      (integrable_const C) (Filter.Eventually.of_forall fun z => by
        simpa only [Real.norm_eq_abs] using hC z)
    simpa only [integral_const, probReal_univ, one_smul] using h)

#print axioms zsc_mixture_mean

end RieszChaos.ProofsB
