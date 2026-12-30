module

public import RieszChaos.Setting.Measures
public import RieszChaos.ProofsB.Zero.ZerTVBasic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace RieszChaos.ProofsB

/-! # TV coupling of the perturbed initial product law (plan section Z4)

For probability densities `f0, h0` on `Phase` and `0 ≤ η ≤ 1`, the mixture
`ft = (1-η) f0 + η h0` has one-particle TV distance at most `η` from `f0`,
hence `N`-fold product laws are within `N η` in the paper's TV distance. -/

/-- A probability density on phase space: nonnegative, integrable, mass one. -/
def ZerProbDens (f : Phase → ℝ) : Prop :=
  (∀ z, 0 ≤ f z) ∧ Integrable f ∧ ∫ z, f z = 1

/-- The real measure of a set under a nonnegative integrable density is the
integral of the density over the set. -/
lemma zer_oneParticle_real (g : Phase → ℝ) (hg : Integrable g) (hnn : ∀ z, 0 ≤ g z)
    (A : Set Phase) (hA : MeasurableSet A) :
    (oneParticleMeasure g).real A = ∫ z in A, g z := by
  unfold oneParticleMeasure
  rw [measureReal_def, withDensity_apply _ hA]
  exact (integral_eq_lintegral_of_nonneg_ae (μ := volume.restrict A)
    (Filter.Eventually.of_forall hnn) hg.aestronglyMeasurable.restrict).symm

/-- The total mass of the one-particle measure of a nonnegative integrable density. -/
lemma zer_oneParticle_univ (g : Phase → ℝ) (hg : Integrable g) (hnn : ∀ z, 0 ≤ g z) :
    oneParticleMeasure g Set.univ = ENNReal.ofReal (∫ z, g z) := by
  unfold oneParticleMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ofReal_integral_eq_lintegral_ofReal hg (Filter.Eventually.of_forall hnn)]

/-- A probability density induces a probability measure. -/
lemma zer_oneParticle_isProb (f : Phase → ℝ) (hf : ZerProbDens f) :
    IsProbabilityMeasure (oneParticleMeasure f) := by
  constructor
  rw [zer_oneParticle_univ f hf.2.1 hf.1, hf.2.2, ENNReal.ofReal_one]

/-- The mixture `(1-η) f0 + η h0` of two probability densities is a probability density. -/
lemma zer_mix_isDens (f0 h0 : Phase → ℝ) (hf : ZerProbDens f0) (hh : ZerProbDens h0)
    {η : ℝ} (h0η : 0 ≤ η) (h1η : η ≤ 1) :
    ZerProbDens (fun z => (1 - η) * f0 z + η * h0 z) := by
  refine ⟨fun z => ?_, ?_, ?_⟩
  · exact add_nonneg (mul_nonneg (by linarith) (hf.1 z)) (mul_nonneg h0η (hh.1 z))
  · exact (hf.2.1.const_mul (1 - η)).add (hh.2.1.const_mul η)
  · rw [integral_add (hf.2.1.const_mul (1 - η)) (hh.2.1.const_mul η),
      integral_const_mul, integral_const_mul, hf.2.2, hh.2.2]
    ring

/-- One-particle TV bound: the mixture is within `η` of `f0` in the paper's TV distance. -/
lemma zer_tv_oneParticle (f0 h0 : Phase → ℝ) (hf : ZerProbDens f0) (hh : ZerProbDens h0)
    {η : ℝ} (h0η : 0 ≤ η) (h1η : η ≤ 1) :
    tvDistPaper (oneParticleMeasure (fun z => (1 - η) * f0 z + η * h0 z))
      (oneParticleMeasure f0) ≤ η := by
  have hft := zer_mix_isDens f0 h0 hf hh h0η h1η
  haveI := zer_oneParticle_isProb _ hft
  haveI := zer_oneParticle_isProb f0 hf
  haveI := zer_oneParticle_isProb h0 hh
  rw [tvDistPaper_eq_iSup_measurableSet]
  have : Nonempty {s : Set Phase // MeasurableSet s} := ⟨⟨∅, MeasurableSet.empty⟩⟩
  refine ciSup_le fun s => ?_
  have hs := s.2
  have key : (oneParticleMeasure (fun z => (1 - η) * f0 z + η * h0 z)).real s.1
      - (oneParticleMeasure f0).real s.1
      = η * ((oneParticleMeasure h0).real s.1 - (oneParticleMeasure f0).real s.1) := by
    rw [zer_oneParticle_real _ hft.2.1 hft.1 s.1 hs,
      zer_oneParticle_real f0 hf.2.1 hf.1 s.1 hs,
      zer_oneParticle_real h0 hh.2.1 hh.1 s.1 hs,
      integral_add ((hf.2.1.const_mul (1 - η)).integrableOn)
        ((hh.2.1.const_mul η).integrableOn),
      integral_const_mul, integral_const_mul]
    ring
  have hb1 : |(oneParticleMeasure h0).real s.1 - (oneParticleMeasure f0).real s.1| ≤ 1 := by
    have a1 := measureReal_nonneg (μ := oneParticleMeasure h0) (s := s.1)
    have a2 := measureReal_nonneg (μ := oneParticleMeasure f0) (s := s.1)
    have a3 := measureReal_le_one (μ := oneParticleMeasure h0) (s := s.1)
    have a4 := measureReal_le_one (μ := oneParticleMeasure f0) (s := s.1)
    rw [abs_le]
    constructor <;> linarith
  rw [key, abs_mul, abs_of_nonneg h0η]
  calc η * |(oneParticleMeasure h0).real s.1 - (oneParticleMeasure f0).real s.1|
      ≤ η * 1 := mul_le_mul_of_nonneg_left hb1 h0η
    _ = η := mul_one η

/-- Zero-density coupling for the initial product law (TeX 2072-2076):
`TV(initialProductLaw ft N, initialProductLaw f0 N) ≤ N η`. -/
theorem zer_tv_product (f0 h0 : Phase → ℝ) (hf : ZerProbDens f0) (hh : ZerProbDens h0)
    {η : ℝ} (h0η : 0 ≤ η) (h1η : η ≤ 1) (N : ℕ) :
    tvDistPaper (initialProductLaw (fun z => (1 - η) * f0 z + η * h0 z) N)
      (initialProductLaw f0 N) ≤ (N : ℝ) * η := by
  have hft := zer_mix_isDens f0 h0 hf hh h0η h1η
  haveI := zer_oneParticle_isProb _ hft
  haveI := zer_oneParticle_isProb f0 hf
  unfold initialProductLaw productMeasure
  refine le_trans (zer_tv_pi _ _ N) ?_
  exact mul_le_mul_of_nonneg_left (zer_tv_oneParticle f0 h0 hf hh h0η h1η) (Nat.cast_nonneg N)

/-- Time-indexed version: for families `f t, h t` of probability densities,
`TV(productLaw ft t N, productLaw f t N) ≤ N η` with `ft t = (1-η) f t + η h t`. -/
theorem zer_tv_productLaw (f h : ℝ → Phase → ℝ) (hf : ∀ t, ZerProbDens (f t))
    (hh : ∀ t, ZerProbDens (h t)) {η : ℝ} (h0η : 0 ≤ η) (h1η : η ≤ 1) (t : ℝ) (N : ℕ) :
    tvDistPaper (productLaw (fun s z => (1 - η) * f s z + η * h s z) t N)
      (productLaw f t N) ≤ (N : ℝ) * η :=
  zer_tv_product (f t) (h t) (hf t) (hh t) h0η h1η N

end RieszChaos.ProofsB
