module

public import RieszChaos.ProofsB.InfoGram.ProductBlocks
public import RieszChaos.ProofsB.Dense.MarginalAverage

/-! # Average over one fixed product law of variable-size parameter blocks -/

@[expose] public section
namespace RieszChaos
open MeasureTheory Set
open scoped ENNReal

/-- The posterior bound for any active block, conditional on the other
parameters, is an actual bound under the single fixed product law.
No choice of product space depending on the particle count remains. -/
theorem dense_marginal_block_affinity_under_product
    (ell : ℕ → ℕ) (a : ℕ → ℝ) (ha : ∀ j, 0 < a j)
    (j M N k : ℕ) (hk : k ≤ N) {T t : ℝ} (ht : t ∈ fixedTimeInterval T) (choice : FixedQChoice)
    (x : (∀ k, ParameterSpace (ell k)) → FixedDatumRaw)
    (D : (∀ k : {k : ℕ // k ≠ j}, ParameterSpace (ell k.1)) → ParameterizedLaw (ell j))
    (S : (∀ k : {k : ℕ // k ≠ j}, ParameterSpace (ell k.1)) → ℝ → Config N → Config N)
    (A : ℝ≥0∞)
    (hM : Measurable fun p =>
      denseActualMarginalAffinity choice N k (fixedDatumFlows (x p) N) (fixedDatumProfile (x p)) t) :
    let μ := Measure.infinitePi (fun k : {k : ℕ // k ≠ j} => uniformParameterMeasure (a k.1) (ell k.1))
    let X := fun ω η => x (infoGram_patch_block (X := fun k => ParameterSpace (ell k)) j (ω,η))
    (∀ᵐ ω ∂μ, ∀ᵐ η ∂uniformParameterMeasure (a j) (ell j),
      IsFiniteFixedDatum M T (X ω η) ∧ fixedDatumFlows (X ω η) N = S ω ∧
      (D ω).f0 η = fixedDatumProfile (X ω η) 0 ∧
      (D ω).qt N t η = fixedQ choice (fixedDatumProfile (X ω η)) N t) →
    (∀ᵐ ω ∂μ, PosteriorDensityAssumptions (D ω) (a j) N t ∧
      IsRieszParticleFlow 2 (S ω) ∧
      posteriorAveragedAffinity hk (S ω) (D ω) (a j) t ≤ A) →
    (∫⁻ p, ENNReal.ofReal
      (denseActualMarginalAffinity choice N k (fixedDatumFlows (x p) N) (fixedDatumProfile (x p)) t)
      ∂Measure.infinitePi (fun k => uniformParameterMeasure (a k) (ell k))) ≤ A := by
  classical
  letI (k : ℕ) : IsProbabilityMeasure (uniformParameterMeasure (a k) (ell k)) :=
    isProbabilityMeasure_uniformParameterMeasure (ha k)
  letI (k : {k : ℕ // k ≠ j}) : IsProbabilityMeasure (uniformParameterMeasure (a k.1) (ell k.1)) :=
    isProbabilityMeasure_uniformParameterMeasure (ha k.1)
  intro μ X hdata hpost
  have hp := infoGram_patch_block_preserving (fun k : ℕ => uniformParameterMeasure (a k) (ell k)) j
  have hMeas := hM.comp hp.measurable
  have H := dense_average_independent_block μ hk (ha j) ht choice X D S A hMeas hdata hpost
  have hmap := lintegral_map (μ := μ.prod (uniformParameterMeasure (a j) (ell j))) (ENNReal.measurable_ofReal.comp hM) hp.measurable
  rw [hp.map_eq] at hmap
  exact hmap.le.trans H

end RieszChaos
