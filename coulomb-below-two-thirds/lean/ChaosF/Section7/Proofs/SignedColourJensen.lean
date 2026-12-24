module

public import ChaosF.Section7.Proofs.SignedColourMean
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Probability.ConditionalProbability

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The tuple-colour decoupling inequality before any probabilistic
tail estimate. Apply it to a convex impulse penalty on the sum of
centred sources. -/
theorem signed_colour_jensen {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T J : Finset ι) (hTJ : Disjoint T J) (v : ι → E) (Φ : E → ℝ)
    (hΦ : ConvexOn ℝ univ Φ) (hcΦ : Continuous Φ) :
    let μ := signedColourLaw ι
    let A : Set (ι → Bool) := {c | ∀ i∈T, c i = true}
    (μ A).toReal * Φ (∑ j∈J, v j) ≤
      ∫ c in A, Φ (∑ j ∈ J, if c j = false then (2:ℝ) • v j else 0) ∂μ := by
  classical
  let μ := signedColourLaw ι
  let A : Set (ι → Bool) := {c | ∀ i∈T, c i = true}
  let Y := fun c : ι → Bool => ∑ j ∈ J, if c j = false then (2:ℝ) • v j else 0
  let ν := (μ A)⁻¹ • μ.restrict A
  haveI : IsProbabilityMeasure μ := by unfold μ signedColourLaw; infer_instance
  have he : μ A = (2 : ℝ≥0∞)⁻¹ ^ T.card := signed_colour_cylinder T (fun _ => true)
  have hn : μ A ≠ 0 := by
    rw [he]
    exact pow_ne_zero _ (by norm_num)
  have hpos : 0 < (μ A).toReal := ENNReal.toReal_pos hn (measure_ne_top μ A)
  haveI : IsProbabilityMeasure ν := cond_isProbabilityMeasure hn
  have hEY : ∫ c, Y c ∂ν = ∑ j ∈ J, v j := by
    change ∫ c, Y c ∂((μ A)⁻¹ • μ.restrict A) = _
    rw [integral_smul_measure,ENNReal.toReal_inv]
    have hi : ∫ c in A, Y c ∂μ = (μ A).toReal • ∑ j∈J, v j :=
      signed_colour_source_mean T J hTJ v
    rw [hi,smul_smul,inv_mul_cancel₀ hpos.ne',one_smul]
  have hj := hΦ.map_integral_le (μ := ν) (f := Y) hcΦ.continuousOn isClosed_univ
    (ae_of_all _ fun _ => mem_univ _) Integrable.of_finite Integrable.of_finite
  rw [hEY] at hj
  change Φ (∑ j ∈ J, v j) ≤ ∫ c, Φ (Y c) ∂((μ A)⁻¹ • μ.restrict A) at hj
  rw [integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul] at hj
  change (μ A).toReal * Φ (∑ j∈J, v j) ≤ ∫ c in A, Φ (Y c) ∂μ
  exact (le_inv_mul_iff₀ hpos).mp hj

end ChaosF.S7
