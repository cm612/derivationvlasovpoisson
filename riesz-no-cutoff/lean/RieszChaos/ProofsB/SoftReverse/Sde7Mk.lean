module

public import RieszChaos.ProofsB.SoftReverse.Sde7Q2

/-! # M6d: five-term Minkowski inequality and integrability helpers (prefix `sde7_`) -/

@[expose] public section

open MeasureTheory Set Filter Topology Finset
open scoped InnerProductSpace RealInnerProductSpace ENNReal

namespace RieszChaos.ProofsB

open RieszChaos.ProofsB.E4Inc

/-- Pointwise five-term square inequality. -/
lemma sde7_sq5_pt (a b c d e : ℝ) :
    (a + b + c + d - e) ^ 2 ≤ 5 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (a + e),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (b + e), sq_nonneg (c - d),
    sq_nonneg (c + e), sq_nonneg (d + e)]

/-- Integrated five-term Minkowski inequality on a probability space. -/
lemma sde7_mink5 {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    (a b c d e : X → ℝ) (ha : Integrable (fun x => a x ^ 2) ν)
    (hb : Integrable (fun x => b x ^ 2) ν) (hc : Integrable (fun x => c x ^ 2) ν)
    (hd : Integrable (fun x => d x ^ 2) ν) (he : Integrable (fun x => e x ^ 2) ν) :
    ∫ x, (a x + b x + c x + d x - e x) ^ 2 ∂ν
      ≤ 5 * (∫ x, a x ^ 2 ∂ν + ∫ x, b x ^ 2 ∂ν + ∫ x, c x ^ 2 ∂ν + ∫ x, d x ^ 2 ∂ν
          + ∫ x, e x ^ 2 ∂ν) := by
  have hint : Integrable (fun x => 5 * (a x ^ 2 + b x ^ 2 + c x ^ 2 + d x ^ 2 + e x ^ 2)) ν :=
    (((((ha.add hb).add hc).add hd).add he).const_mul 5)
  have h1 : Integrable (fun x => a x ^ 2 + b x ^ 2 + c x ^ 2 + d x ^ 2) ν :=
    ((ha.add hb).add hc).add hd
  have h2 : Integrable (fun x => a x ^ 2 + b x ^ 2 + c x ^ 2) ν := (ha.add hb).add hc
  have h3 : Integrable (fun x => a x ^ 2 + b x ^ 2) ν := ha.add hb
  have hI : ∫ x, 5 * (a x ^ 2 + b x ^ 2 + c x ^ 2 + d x ^ 2 + e x ^ 2) ∂ν
      = 5 * (∫ x, a x ^ 2 ∂ν + ∫ x, b x ^ 2 ∂ν + ∫ x, c x ^ 2 ∂ν + ∫ x, d x ^ 2 ∂ν
          + ∫ x, e x ^ 2 ∂ν) := by
    rw [integral_const_mul, integral_add h1 he, integral_add h2 hd, integral_add h3 hc,
      integral_add ha hb]
  rw [← hI]
  exact integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) hint
    (ae_of_all _ fun x => sde7_sq5_pt (a x) (b x) (c x) (d x) (e x))

/-- Squares of bounded measurable real functions are integrable on a probability space. -/
lemma sde7_sq_int {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    {f : X → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    Integrable (fun x => f x ^ 2) ν := by
  refine integrable_bdd_prob (hf.pow_const 2) (C := M ^ 2) (fun x => ?_)
  have h1 : |f x ^ 2| = |f x| ^ 2 := abs_pow _ _
  rw [h1]
  exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2

/-- The square of `N^(-1/2)` is `N⁻¹`. -/
lemma sde7_rpow_half_sq {N : ℝ} (hN : 0 ≤ N) :
    (N ^ (-1 / 2 : ℝ)) ^ 2 = N⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN]
  norm_num
  exact Real.rpow_neg_one N

end RieszChaos.ProofsB
