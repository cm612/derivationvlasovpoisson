module

public import RieszChaos.ProofsB.M2FourthPair.FourthMain
public import RieszChaos.ProofsB.E4DiscSup.E4DiscSupFrame
public import RieszChaos.ProofsB.E4DiscSup.E4DiscSupProjection
public import RieszChaos.ProofsB.E4DiscSup.E4DiscSupIncMain
public import RieszChaos.ProofsB.E4Free.E4FreeCompIdentityA
public import RieszChaos.ProofsB.M2TruncatedQuadraticAvg

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology Finset
open scoped Topology ENNReal NNReal BigOperators

namespace RieszChaos.ProofsB.M2PairFourth

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E3 RieszChaos.ProofsB.E4Inc

/-- Weighted Cauchy–Schwarz: `(∫ f g)² ≤ (∫ f² |g|)(∫ |g|)` for bounded
measurable `f, g` on a probability space. -/
lemma integral_mul_sq_le_weighted {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [IsProbabilityMeasure ν] {f g : Y → ℝ} (hfm : Measurable f) (hgm : Measurable g)
    {MF MG : ℝ} (hMF0 : 0 ≤ MF) (hMG0 : 0 ≤ MG)
    (hfb : ∀ y, |f y| ≤ MF) (hgb : ∀ y, |g y| ≤ MG) :
    (∫ y, f y * g y ∂ν) ^ 2 ≤
      (∫ y, (f y) ^ 2 * |g y| ∂ν) * (∫ y, |g y| ∂ν) := by
  let sg : Y → ℝ := fun y => Real.sqrt |g y|
  let sf : Y → ℝ := fun y => |f y| * sg y
  have hgabs : Measurable fun y => |g y| := hgm.abs
  have hsgl : Measurable sg := Real.continuous_sqrt.measurable.comp hgabs
  have hsfl : Measurable sf := hfm.abs.mul hsgl
  have hsg_nonneg : ∀ y, 0 ≤ sg y := fun y => Real.sqrt_nonneg _
  have hsf_nonneg : ∀ y, 0 ≤ sf y := fun y => mul_nonneg (abs_nonneg _) (hsg_nonneg y)
  have hsg_bdd : ∀ y, |sg y| ≤ Real.sqrt MG := by
    intro y
    rw [abs_of_nonneg (hsg_nonneg y)]
    exact Real.sqrt_le_sqrt (hgb y)
  have hsg_le : ∀ y, sg y ≤ Real.sqrt MG := by
    intro y
    have h := hsg_bdd y
    rw [abs_of_nonneg (hsg_nonneg y)] at h
    exact h
  have hsf_bdd : ∀ y, |sf y| ≤ MF * Real.sqrt MG := by
    intro y
    rw [abs_of_nonneg (hsf_nonneg y)]
    dsimp only [sf]
    exact mul_le_mul (hfb y) (hsg_le y) (hsg_nonneg y) hMF0
  have hsf2_int : Integrable (fun y => (sf y) ^ 2) ν := by
    refine integrable_of_bounded_prob (C := (MF * Real.sqrt MG) ^ 2) (hsfl.pow_const 2)
      (by positivity) (fun y => ?_)
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hsf_bdd y) 2
  have hsg2_int : Integrable (fun y => (sg y) ^ 2) ν := by
    refine integrable_of_bounded_prob (C := (Real.sqrt MG) ^ 2) (hsgl.pow_const 2)
      (by positivity) (fun y => ?_)
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hsg_bdd y) 2
  have hCS := real_abs_integral_mul_le_gen (μ := ν) (f := sf) (g := sg)
    hsfl.aemeasurable hsgl.aemeasurable hsf2_int hsg2_int
  -- identify the squared integrals
  have hsf2_eq : ∫ y, (sf y) ^ 2 ∂ν = ∫ y, (f y) ^ 2 * |g y| ∂ν := by
    apply integral_congr_ae; filter_upwards with y
    dsimp [sf, sg]
    rw [mul_pow, sq_abs, Real.sq_sqrt (abs_nonneg (g y))]
  have hsg2_eq : ∫ y, (sg y) ^ 2 ∂ν = ∫ y, |g y| ∂ν := by
    apply integral_congr_ae; filter_upwards with y
    dsimp [sg]
    exact Real.sq_sqrt (abs_nonneg (g y))
  have hprod_eq : ∀ y, sf y * sg y = |f y| * |g y| := by
    intro y
    dsimp [sf, sg]
    rw [mul_assoc, Real.mul_self_sqrt (abs_nonneg (g y))]
  have hint_prod_eq : ∫ y, sf y * sg y ∂ν = ∫ y, |f y| * |g y| ∂ν := by
    apply integral_congr_ae; filter_upwards with y; exact hprod_eq y
  have hint_prod_nonneg : 0 ≤ ∫ y, sf y * sg y ∂ν :=
    integral_nonneg fun y => mul_nonneg (hsf_nonneg y) (hsg_nonneg y)
  have h1 : |∫ y, f y * g y ∂ν| ≤ ∫ y, sf y * sg y ∂ν := by
    calc |∫ y, f y * g y ∂ν| ≤ ∫ y, |f y * g y| ∂ν := abs_integral_le_integral_abs
      _ = ∫ y, |f y| * |g y| ∂ν := by
          apply integral_congr_ae; filter_upwards with y; rw [abs_mul]
      _ = ∫ y, sf y * sg y ∂ν := hint_prod_eq.symm
  have h2 : ∫ y, sf y * sg y ∂ν ≤
      Real.sqrt (∫ y, (sf y) ^ 2 ∂ν) * Real.sqrt (∫ y, (sg y) ^ 2 ∂ν) :=
    (abs_le.mp hCS).2
  have h3 : |∫ y, f y * g y ∂ν| ≤
      Real.sqrt (∫ y, (f y) ^ 2 * |g y| ∂ν) * Real.sqrt (∫ y, |g y| ∂ν) := by
    calc |∫ y, f y * g y ∂ν| ≤ ∫ y, sf y * sg y ∂ν := h1
      _ ≤ Real.sqrt (∫ y, (sf y) ^ 2 ∂ν) * Real.sqrt (∫ y, (sg y) ^ 2 ∂ν) := h2
      _ = Real.sqrt (∫ y, (f y) ^ 2 * |g y| ∂ν) * Real.sqrt (∫ y, |g y| ∂ν) := by
          rw [hsf2_eq, hsg2_eq]
  have hA0 : 0 ≤ ∫ y, (f y) ^ 2 * |g y| ∂ν := integral_nonneg fun y =>
    mul_nonneg (sq_nonneg _) (abs_nonneg _)
  have hB0 : 0 ≤ ∫ y, |g y| ∂ν := integral_nonneg fun y => abs_nonneg _
  have hsq : (∫ y, f y * g y ∂ν) ^ 2 ≤
      (Real.sqrt (∫ y, (f y) ^ 2 * |g y| ∂ν) * Real.sqrt (∫ y, |g y| ∂ν)) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h3 2
  have hrhs : (Real.sqrt (∫ y, (f y) ^ 2 * |g y| ∂ν) *
      Real.sqrt (∫ y, |g y| ∂ν)) ^ 2 =
      (∫ y, (f y) ^ 2 * |g y| ∂ν) * (∫ y, |g y| ∂ν) := by
    rw [mul_pow]
    exact congrArg₂ (· * ·) (Real.sq_sqrt hA0) (Real.sq_sqrt hB0)
  exact hsq.trans_eq hrhs

end RieszChaos.ProofsB.M2PairFourth
