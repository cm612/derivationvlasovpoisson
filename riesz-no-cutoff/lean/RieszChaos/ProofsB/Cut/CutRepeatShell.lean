module

public import RieszChaos.ProofsB.Cut.CutDefs
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory
open scoped BigOperators

/-- Conditional repeated-pair bound from the deterministic visit bound and
the first moment on each shell. The measure may be restricted to the good set. -/
theorem cut_repeat_shell_conditional {X ι : Type*} [MeasurableSpace X]
    {μ : Measure X} (I : Finset ι) {P : X → ℝ} {F : ι → X → ℝ}
    {r : ι → ℝ} {d h R A B : ℝ} (hd : 0 ≤ d) (hh : 0 ≤ h)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hr : ∀ i ∈ I, 0 < r i ∧ r i ≤ R)
    (hi : ∀ i ∈ I, Integrable (F i) μ)
    (hpt : ∀ᵐ x ∂μ, 0 ≤ P x ∧ P x ≤ ∑ i ∈ I, F i x)
    (hcap : ∀ i ∈ I, ∀ᵐ x ∂μ, 0 ≤ F i x ∧ F i x ≤ A * r i ^ (-1 + d))
    (hmean : ∀ i ∈ I, ∫ x, F i x ∂μ ≤ B * h * r i ^ (1 + d)) :
    ∫ x, P x ^ 2 ∂μ ≤ (I.card : ℝ) ^ 2 * (A * B * h * R ^ (2 * d)) := by
  let c : ι → ℝ := fun i => A * r i ^ (-1 + d)
  have hdom : ∀ᵐ x ∂μ, P x ^ 2 ≤ (I.card : ℝ) * ∑ i ∈ I, c i * F i x := by
    have hcaps : ∀ᵐ x ∂μ, ∀ i ∈ I, 0 ≤ F i x ∧ F i x ≤ c i :=
      (ae_ball_iff I.finite_toSet.countable).2 hcap
    filter_upwards [hpt, hcaps] with x hx hc
    calc
      P x ^ 2 ≤ (∑ i ∈ I, F i x) ^ 2 := pow_le_pow_left₀ hx.1 hx.2 2
      _ ≤ (I.card : ℝ) * ∑ i ∈ I, (F i x) ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ _ := by
        gcongr with i hi'
        exact by rw [pow_two]; exact mul_le_mul_of_nonneg_right (hc i hi').2 (hc i hi').1
  have hI : Integrable (fun x => ∑ i ∈ I, c i * F i x) μ :=
    integrable_finsetSum I (fun i hi' => (hi i hi').const_mul _)
  calc
    _ ≤ ∫ x, (I.card : ℝ) * ∑ i ∈ I, c i * F i x ∂μ :=
      integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg (P x)) (hI.const_mul _) hdom
    _ = (I.card : ℝ) * ∑ i ∈ I, c i * ∫ x, F i x ∂μ := by
      rw [integral_const_mul, integral_finsetSum I (fun i hi' => (hi i hi').const_mul _)]
      simp_rw [integral_const_mul]
    _ ≤ (I.card : ℝ) * ∑ _i ∈ I, A * B * h * R ^ (2 * d) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi' => ?_) (by positivity)
      have hri := hr i hi'
      have hc : 0 ≤ c i := mul_nonneg hA (Real.rpow_nonneg hri.1.le _)
      calc
        _ ≤ c i * (B * h * r i ^ (1 + d)) :=
          mul_le_mul_of_nonneg_left (hmean i hi') hc
        _ = A * B * h * r i ^ (2 * d) := by
          dsimp [c]
          rw [show 2 * d = (-1 + d) + (1 + d) by ring, Real.rpow_add hri.1 (-1 + d) (1 + d)]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hri.1.le hri.2 (by positivity)) (by positivity)
    _ = _ := by simp; ring

end RieszChaos.ProofsB
