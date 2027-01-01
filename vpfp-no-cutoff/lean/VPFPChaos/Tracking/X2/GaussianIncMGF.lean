module

public import VPFPChaos.Infra.Dynkin.Moments
public import VPFPChaos.Infra.Dynkin.Space
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Unique

/-!
# X2: conditional Gaussian MGF of noise increments

Part C's `law_incr` and `indep_incr` identify the law and independence of the
noise increment `incr t h`.  This file computes the unconditional and
conditional moment generating functions of any linear functional of the
increment:
`E[exp (lam * <c, incr t h>) | filt t] = exp (h * lam^2 * |c|^2 / 2)`.

These are the finite-dimensional Gaussian inputs used by the discrete-mesh
conditional MGF estimate for the X2 martingales.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos.Dynkin CoulombCutoff MeasureTheory ProbabilityTheory Set Classical
open scoped NNReal ENNReal

/-- Coordinate exponential moment of the one-dimensional standard Gaussian. -/
private lemma trkX2_gaussianReal_exp_integral (a : ℝ) :
    ∫ x : ℝ, Real.exp (a * x) ∂(gaussianReal 0 1) = Real.exp (a ^ 2 / 2) := by
  have h := congrFun (ProbabilityTheory.mgf_id_gaussianReal (μ := 0) (v := 1)) a
  simpa [ProbabilityTheory.mgf] using h

/-- Exponential moment of a multiple of a linear functional of `stdGaussian Pos`. -/
theorem trkX2_integral_exp_mul_inner_stdGaussian (a : ℝ) (c : Pos) :
    ∫ z : Pos, Real.exp (a * inner ℝ c z) ∂(stdGaussian Pos) =
      Real.exp (a ^ 2 * ‖c‖ ^ 2 / 2) := by
  have hmap : (Measure.pi fun _ : Fin 3 => gaussianReal 0 1).map (WithLp.toLp 2) =
      stdGaussian Pos := ProbabilityTheory.map_pi_eq_stdGaussian
  have htoLp : Measurable (WithLp.toLp 2 : (Fin 3 → ℝ) → Pos) := WithLp.measurable_toLp 2 _
  have hmeas_exp : Measurable fun z : Pos => Real.exp (a * inner ℝ c z) :=
    Real.measurable_exp.comp (measurable_const.mul
      (continuous_const.inner continuous_id).measurable)
  rw [← hmap, integral_map htoLp.aemeasurable hmeas_exp.aestronglyMeasurable]
  have hinner : ∀ x : Fin 3 → ℝ,
      a * inner ℝ c (WithLp.toLp 2 x) = ∑ j : Fin 3, (a * c j) * x j := by
    intro x
    rw [PiLp.inner_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  simp_rw [hinner, Real.exp_sum]
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (fun j : Fin 3 => fun x : ℝ => Real.exp ((a * c j) * x))]
  have hprod : ∏ j : Fin 3, (∫ x : ℝ, Real.exp ((a * c j) * x) ∂(gaussianReal 0 1)) =
      ∏ j : Fin 3, Real.exp ((a * c j) ^ 2 / 2) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    exact trkX2_gaussianReal_exp_integral (a * c j)
  rw [hprod, ← Real.exp_sum]
  congr 1
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Exponential moment of `inner c ·` under `gaussPos h`. -/
theorem trkX2_integral_exp_inner_gaussPos (c : Pos) (h : ℝ≥0) :
    ∫ y : Pos, Real.exp (inner ℝ c y) ∂(gaussPos h) =
      Real.exp ((h : ℝ) * ‖c‖ ^ 2 / 2) := by
  have hmeas : Measurable fun y : Pos => Real.exp (inner ℝ c y) :=
    Real.measurable_exp.comp (continuous_const.inner continuous_id).measurable
  rw [integral_gaussPos_eq hmeas]
  have hscale : ∀ z : Pos,
      Real.exp (inner ℝ c (Real.sqrt h • z)) =
        Real.exp (Real.sqrt h * inner ℝ c z) := by
    intro z
    rw [real_inner_smul_right]
  simp_rw [hscale]
  rw [trkX2_integral_exp_mul_inner_stdGaussian]
  congr 1
  rw [Real.sq_sqrt (NNReal.coe_nonneg h)]

/-- Exponential moment of a scaled linear functional under `gaussPos h`. -/
theorem trkX2_integral_exp_mul_inner_gaussPos (a : ℝ) (c : Pos) (h : ℝ≥0) :
    ∫ y : Pos, Real.exp (a * inner ℝ c y) ∂(gaussPos h) =
      Real.exp ((h : ℝ) * a ^ 2 * ‖c‖ ^ 2 / 2) := by
  have hmeas : Measurable fun y : Pos => Real.exp (a * inner ℝ c y) :=
    Real.measurable_exp.comp (measurable_const.mul
      (continuous_const.inner continuous_id).measurable)
  rw [integral_gaussPos_eq hmeas]
  have hscale : ∀ z : Pos,
      Real.exp (a * inner ℝ c (Real.sqrt h • z)) =
        Real.exp ((a * Real.sqrt h) * inner ℝ c z) := by
    intro z
    rw [real_inner_smul_right]
    ring_nf
  simp_rw [hscale]
  rw [trkX2_integral_exp_mul_inner_stdGaussian]
  congr 1
  have : (a * Real.sqrt h) ^ 2 = a ^ 2 * (h : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (NNReal.coe_nonneg h)]
  rw [this]
  ring

/-- MGF of any linear functional of the `N`-particle noise increment. -/
theorem trkX2_integral_exp_lin_incr
    {U : Type*} [MeasurableSpace U] {ν : Measure U} [IsProbabilityMeasure ν]
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W) (t h : ℝ≥0) (N : ℕ)
    (c : Fin N → Pos) (lam : ℝ) :
    ∫ p, Real.exp (lam * ∑ i : Fin N, inner ℝ (c i) (incr t h p i)) ∂(Pr ν W)
      = Real.exp ((h : ℝ) * lam ^ 2 * ∑ i : Fin N, ‖c i‖ ^ 2 / 2) := by
  have hmeasH : Measurable fun x : Fin N → Pos =>
      Real.exp (lam * ∑ i : Fin N, inner ℝ (c i) (x i)) :=
    Real.measurable_exp.comp (measurable_const.mul
      (Finset.measurable_sum _ fun i _ =>
        (continuous_const.inner (continuous_apply i)).measurable))
  rw [integral_incr_eq (ν := ν) hW t h hmeasH]
  have hexp : ∀ x : Fin N → Pos,
      Real.exp (lam * ∑ i : Fin N, inner ℝ (c i) (x i)) =
        ∏ i : Fin N, Real.exp (lam * inner ℝ (c i) (x i)) := by
    intro x
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum]
  simp_rw [hexp]
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (fun i : Fin N => fun y : Pos => Real.exp (lam * inner ℝ (c i) y))]
  have hprod : ∏ i : Fin N, (∫ y : Pos, Real.exp (lam * inner ℝ (c i) y) ∂(gaussPos h)) =
      ∏ i : Fin N, Real.exp ((h : ℝ) * lam ^ 2 * ‖c i‖ ^ 2 / 2) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    exact trkX2_integral_exp_mul_inner_gaussPos lam (c i) h
  rw [hprod, ← Real.exp_sum]
  congr 1
  have hstep : ∀ i : Fin N,
      (h : ℝ) * lam ^ 2 * ‖c i‖ ^ 2 / 2 = ((h : ℝ) * lam ^ 2) * (‖c i‖ ^ 2 / 2) := by
    intro i; ring
  simp_rw [hstep]
  rw [← Finset.mul_sum]

/-- Conditional exponential moment of any linear functional of the noise increment. -/
theorem trkX2_condExp_exp_lin_incr
    {U : Type*} [MeasurableSpace U] {ν : Measure U} [IsProbabilityMeasure ν]
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W) (t h : ℝ≥0) (N : ℕ)
    (c : Fin N → Pos) (lam : ℝ) :
    (Pr (N := N) ν W)[fun p =>
        Real.exp (lam * ∑ i : Fin N, inner ℝ (c i) (incr (U := U) t h p i)) |
        VPFPChaos.Dynkin.filt (U := U) (N := N) t]
      =ᵐ[Pr (N := N) ν W]
      fun _ => Real.exp ((h : ℝ) * lam ^ 2 * ∑ i : Fin N, ‖c i‖ ^ 2 / 2) := by
  have hWprob := hW.isProbabilityMeasure
  have hPprob : IsProbabilityMeasure (Pr (N := N) ν W) := inferInstance
  let H : (Fin N → Pos) → ℝ := fun x =>
    Real.exp (lam * ∑ i : Fin N, inner ℝ (c i) (x i))
  let K : ℝ := Real.exp ((h : ℝ) * lam ^ 2 * ∑ i : Fin N, ‖c i‖ ^ 2 / 2)
  let Y : Samp U N → ℝ := fun p => H (incr t h p)
  have hHm : Measurable H :=
    Real.measurable_exp.comp (measurable_const.mul
      (Finset.measurable_sum _ fun i _ =>
        (continuous_const.inner (continuous_apply i)).measurable))
  have hYm : Measurable Y := hHm.comp (measurable_incr (U := U) t h)
  have hYint_eq : ∫ p, Y p ∂(Pr (N := N) ν W) = K := by
    simpa [Y, H, K] using
      (trkX2_integral_exp_lin_incr (U := U) (ν := ν) (W := W) hW t h N c lam)
  have hYint : Integrable Y (Pr (N := N) ν W) := by
    by_contra hnot
    have hzero : ∫ p, Y p ∂(Pr (N := N) ν W) = 0 := integral_undef hnot
    rw [hYint_eq] at hzero
    exact (ne_of_gt (Real.exp_pos _)) hzero
  have hKpos : 0 < K := Real.exp_pos _
  refine (ae_eq_condExp_of_forall_setIntegral_eq
    (μ := Pr (N := N) ν W)
    (m := VPFPChaos.Dynkin.filt (U := U) (N := N) t)
    (m₀ := inferInstance) (VPFPChaos.Dynkin.filt_le t) (f := Y) (g := fun _ => K)
    hYint ?_ ?_ stronglyMeasurable_const.aestronglyMeasurable).symm
  · intro s hs hfin
    exact (integrable_const K).integrableOn
  · intro s hs hfin
    have hsm : MeasurableSet s := VPFPChaos.Dynkin.filt_le t s hs
    -- Compare the integral of `Y` over `s` with the product of `∫ 1_s` and `∫ Y`.
    let G : Samp U N → ℝ := s.indicator fun _ => (1 : ℝ)
    have hGm : Measurable[VPFPChaos.Dynkin.filt (U := U) (N := N) t] G := by
      exact measurable_const.indicator hs
    have hGb : ∀ p, |G p| ≤ 1 := by
      intro p
      by_cases hp : p ∈ s <;> simp [G, hp]
    have hHi : Integrable (fun p => H (incr t h p)) (Pr (N := N) ν W) := hYint
    have hkey := integral_mul_incr (U := U) (ν := ν) (N := N) hW t h hGm hGb hHm hHi
    have hGY : (fun p => G p * Y p) = s.indicator Y := by
      funext p
      by_cases hp : p ∈ s <;> simp [G, Y, hp]
    have hG1 : (fun p => G p) = s.indicator fun _ => (1 : ℝ) := rfl
    have hright : ∫ p, G p ∂(Pr (N := N) ν W) = (Pr (N := N) ν W).real s := by
      rw [hG1, integral_indicator_const (1 : ℝ) hsm]
      simp
    have hsetY : ∫ p in s, Y p ∂(Pr (N := N) ν W) =
        (Pr (N := N) ν W).real s * K := by
      rw [hGY, integral_indicator hsm, hright, hYint_eq] at hkey
      exact hkey
    rw [setIntegral_const, smul_eq_mul]
    exact hsetY.symm

end VPFPChaos.Tracking.X2
