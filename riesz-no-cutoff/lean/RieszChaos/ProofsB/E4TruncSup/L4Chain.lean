module

public import RieszChaos.ProofsB.E4TruncSup.L4Sup

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval ENNReal NNReal BigOperators

namespace RieszChaos.ProofsB.M2L4

section Chain

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- `L¹` consequence of the `L⁴` dyadic chaining bound: the terminal supremum
has `L¹` norm at most `16 A √(T - s)`. -/
theorem dyadic_terminal_sup_lintegral_le
    (E : X → ℝ → ℝ) {s T A : ℝ} (hsT : s ≤ T) (hA : 0 ≤ A)
    (hzero : ∀ x, E x s = 0)
    (hcont : ∀ x, ContinuousOn (fun t => E x t) (Set.Icc s T))
    (hmeas : ∀ t ∈ Set.Icc s T, Measurable (fun x => E x t))
    (hinc : ∀ t t', s ≤ t → t ≤ t' → t' ≤ T →
      ∫⁻ x, ENNReal.ofReal ((E x t' - E x t) ^ 4) ∂μ ≤
        ENNReal.ofReal (A ^ 4 * (t' - t) ^ 2)) :
    ∫⁻ x, sSup (Set.range fun t : Set.Icc s T => ENNReal.ofReal |E x t.1|) ∂μ ≤
      ENNReal.ofReal (16 * A * Real.sqrt (T - s)) := by
  let F : X → ENNReal := fun x =>
    sSup (Set.range fun t : Set.Icc s T => ENNReal.ofReal |E x t.1|)
  have hF_meas : AEMeasurable F μ :=
    (ecq_sSup_window_measurable s T E hcont hmeas).aemeasurable
  have hpq : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]; norm_num
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
    (f := F) (g := fun _ : X => (1 : ℝ≥0∞)) hF_meas aemeasurable_const
  have hfun : (fun x : X => (F * fun _ : X => (1 : ℝ≥0∞)) x) = F := by
    funext x; simp
  rw [hfun] at hCS
  have h1sq : (fun _ : X => (1 : ℝ≥0∞) ^ (2 : ℝ)) = fun _ : X => (1 : ℝ≥0∞) := by
    funext x; norm_num
  rw [h1sq] at hCS
  have hone : (∫⁻ _x : X, (1 : ℝ≥0∞) ∂μ) = 1 := by simp
  rw [hone] at hCS
  have hCS' : ∫⁻ x, F x ∂μ ≤ (∫⁻ x, F x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
    simpa using hCS
  have hsq := dyadic_terminal_sup_lintegral_sq_le E hsT hA hzero hcont hmeas hinc
  have hsq' : ∫⁻ x, F x ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal (256 * A ^ 2 * (T - s)) := by
    have hrw : (fun x => F x ^ (2 : ℝ)) = fun x =>
        (sSup (Set.range fun t : Set.Icc s T => ENNReal.ofReal |E x t.1|)) ^ 2 := by
      funext x
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
    rw [hrw]
    exact hsq
  calc ∫⁻ x, F x ∂μ
      ≤ (∫⁻ x, F x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := hCS'
    _ ≤ (ENNReal.ofReal (256 * A ^ 2 * (T - s))) ^ (1 / 2 : ℝ) := by
        apply ENNReal.rpow_le_rpow _ (by norm_num)
        exact hsq'
    _ = ENNReal.ofReal (16 * A * Real.sqrt (T - s)) := by
        have hc0 : 0 ≤ 256 * A ^ 2 * (T - s) := by
          have : 0 ≤ T - s := by linarith
          positivity
        rw [ENNReal.ofReal_rpow_of_nonneg hc0 (by norm_num)]
        congr 1
        rw [← Real.sqrt_eq_rpow]
        have hval : 256 * A ^ 2 * (T - s) = (16 * A * Real.sqrt (T - s)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ T - s)]
          norm_num
        rw [hval, Real.sqrt_sq (by positivity)]

end Chain

end RieszChaos.ProofsB.M2L4
