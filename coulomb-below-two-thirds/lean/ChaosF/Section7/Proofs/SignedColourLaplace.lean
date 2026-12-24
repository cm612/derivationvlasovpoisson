module

public import ChaosF.Section7.Proofs.SignedColourJensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory
open scoped ENNReal

/-- The two-colour replacement is compatible with a global exponential
test. The single factor `2^d` compensates for the common probability
that all vertices of a tuple of size `d` receive the prescribed colour. -/
theorem signed_colour_laplace {ι γ E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (V : Finset γ) (T J : γ → Finset ι) (d : ℕ)
    (hcard : ∀ g∈V, (T g).card=d) (hdis : ∀ g∈V, Disjoint (T g) (J g))
    (v : γ → ι → E) (w : γ → ℝ) (hw : ∀ g∈V, 0 ≤ w g)
    (Φ : E → ℝ) (hΦ : ConvexOn ℝ univ Φ) (hcΦ : Continuous Φ) (l : ℝ) (hl : 0 ≤ l) :
    let μ := signedColourLaw ι
    let B := fun c : ι → Bool => ∑ g∈V,
      if ∀ i∈T g, c i = true then w g * Φ (∑ j∈J g, if c j=false then (2:ℝ)•v g j else 0) else 0
    Real.exp (l*(∑ g∈V, w g * Φ (∑ j ∈ J g, v g j))) ≤
      ∫ c, Real.exp (l*((2:ℝ)^d)*B c) ∂μ := by
  classical
  let μ := signedColourLaw ι
  haveI : IsProbabilityMeasure μ := by unfold μ signedColourLaw; infer_instance
  let A := fun g => {c : ι → Bool | ∀ i∈T g, c i = true}
  let Y := fun g (c : ι → Bool) => ∑ j∈J g, if c j=false then (2:ℝ)•v g j else 0
  let B := fun c : ι → Bool => ∑ g∈V, if c∈A g then w g * Φ (Y g c) else 0
  let L := ∑ g∈V, w g * Φ (∑ j ∈ J g, v g j)
  have hA (g) : MeasurableSet (A g) := MeasurableSet.of_discrete
  have ht (g) (hg : g∈V) : (μ (A g)).toReal = ((2:ℝ)⁻¹)^d := by
    change (signedColourLaw ι {c | ∀ i∈T g, c i = true}).toReal = _
    rw [signed_colour_cylinder (T g) (fun _ => true),hcard g hg,ENNReal.toReal_pow,
      ENNReal.toReal_inv]
    norm_num
  have hsum : ((2:ℝ)⁻¹)^d * L ≤ ∫ c, B c ∂μ := by
    unfold L B
    rw [Finset.mul_sum,integral_finsetSum V (fun _ _ => Integrable.of_finite)]
    refine Finset.sum_le_sum fun g hg => ?_
    have hv := signed_colour_jensen (T g) (J g) (hdis g hg) (v g) Φ hΦ hcΦ
    change (μ (A g)).toReal * Φ (∑ j∈J g, v g j) ≤ ∫ c in A g, Φ (Y g c) ∂μ at hv
    rw [ht g hg] at hv
    have he : (fun c => if c∈A g then w g * Φ (Y g c) else 0) =
        (A g).indicator (fun c => w g * Φ (Y g c)) := by
      funext c
      by_cases h : c∈A g <;> simp [Set.indicator,h]
    rw [he,integral_indicator (hA g),integral_const_mul]
    calc
      _ = w g * (((2:ℝ)⁻¹)^d * Φ (∑ j∈J g, v g j)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hv (hw g hg)
  have hd : 0 < (2:ℝ)^d := by positivity
  have hcomp : ((2:ℝ)^d)*(((2:ℝ)⁻¹)^d) = 1 := by rw [←mul_pow, mul_inv_cancel₀ (by norm_num),one_pow]
  have hL : L ≤ (2:ℝ)^d*∫ c, B c ∂μ := by
    have h := mul_le_mul_of_nonneg_left hsum hd.le
    rwa [←mul_assoc,hcomp,one_mul] at h
  let Z := fun c => l*((2:ℝ)^d)*B c
  calc
    _ ≤ Real.exp (∫ c, Z c ∂μ) := by
      unfold Z
      rw [integral_const_mul,mul_assoc,Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left hL hl
    _ ≤ ∫ c, Real.exp (Z c) ∂μ :=
      (convexOn_exp).map_integral_le Real.continuous_exp.continuousOn isClosed_univ
        (ae_of_all _ fun _ => mem_univ _) Integrable.of_finite Integrable.of_finite

end ChaosF.S7
