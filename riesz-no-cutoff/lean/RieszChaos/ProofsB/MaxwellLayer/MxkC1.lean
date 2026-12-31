module

public import RieszChaos.ProofsB.MaxwellLayer.MxwDefs

/-! # Pointwise bounds for the kernel `⟪c(x) - c(x'), K(x - x')⟫` of `StepC` -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw

/-- `‖K(y)‖ = ‖y‖^(-2)` for the Riesz kernel with `α = 2` and `y ≠ 0`. -/
lemma mxk_rieszKernel_two_norm {y : Pos} (hy : y ≠ 0) :
    ‖rieszKernel 2 y‖ = ‖y‖ ^ (-(2 : ℝ)) := by
  rw [rieszKernel_of_ne_zero 2 hy, norm_smul, Real.norm_eq_abs, abs_of_nonneg
    (Real.rpow_nonneg (norm_nonneg _) _)]
  have hn : (0 : ℝ) < ‖y‖ := norm_pos_iff.mpr hy
  rw [show (-(1 + (2 : ℝ))) = -(2 : ℝ) - 1 by norm_num, Real.rpow_sub hn, Real.rpow_one]
  field_simp

/-- The Lipschitz bound of `c` on a ball, with the polynomial growth of `fderiv c`. -/
lemma mxk_c_diff_bound {c : Pos → Pos} (hc : ContDiff ℝ 1 c) {C : ℝ} {k : ℕ}
    (hbd : ∀ x : Pos, ‖c x‖ + ‖fderiv ℝ c x‖ ≤ C * (1 + ‖x‖) ^ k) (x x' : Pos) :
    ‖c x - c x'‖ ≤ C * (1 + ‖x‖ + ‖x'‖) ^ k * ‖x - x'‖ := by
  set R := ‖x‖ + ‖x'‖ with hR
  have hC : 0 ≤ C := by
    have h := hbd 0
    have h1 : 0 ≤ ‖c 0‖ + ‖fderiv ℝ c 0‖ := by positivity
    have h2 : (0 : ℝ) < (1 + ‖(0 : Pos)‖) ^ k := by positivity
    nlinarith [h, h1, h2]
  have hdiff : ∀ y ∈ Metric.closedBall (0 : Pos) R, DifferentiableAt ℝ c y := fun y _ =>
    (hc.differentiable one_ne_zero) y
  have hbound : ∀ y ∈ Metric.closedBall (0 : Pos) R,
      ‖fderiv ℝ c y‖ ≤ C * (1 + R) ^ k := by
    intro y hy
    have hyR : ‖y‖ ≤ R := by
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      exact hy
    have hpow : (1 + ‖y‖) ^ k ≤ (1 + R) ^ k :=
      pow_le_pow_left₀ (by positivity) (by linarith) k
    have h := hbd y
    have hcn : 0 ≤ ‖c y‖ := norm_nonneg _
    have h3 : C * (1 + ‖y‖) ^ k ≤ C * (1 + R) ^ k := mul_le_mul_of_nonneg_left hpow hC
    linarith
  have hx : x ∈ Metric.closedBall (0 : Pos) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [norm_nonneg x', norm_nonneg x]
  have hx' : x' ∈ Metric.closedBall (0 : Pos) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [norm_nonneg x', norm_nonneg x]
  have key := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbound (convex_closedBall _ _)
    hx hx'
  rw [norm_sub_rev (c x), norm_sub_rev x]
  rw [show (1 + R) = 1 + ‖x‖ + ‖x'‖ by rw [hR]; ring] at key
  exact key

/-- Square of the kernel `⟪c(x) - c(x'), K(x - x')⟫` is bounded by a polynomial weight times
`‖x - x'‖^(-2)`. -/
lemma mxk_kernel_sq_le {c : Pos → Pos} (hc : ContDiff ℝ 1 c) {C : ℝ} {k : ℕ} (hC : 0 ≤ C)
    (hbd : ∀ x : Pos, ‖c x‖ + ‖fderiv ℝ c x‖ ≤ C * (1 + ‖x‖) ^ k) (x x' : Pos) :
    (⟪c x - c x', rieszKernel 2 (x - x')⟫_ℝ) ^ 2 ≤
      C ^ 2 * (1 + ‖x‖ + ‖x'‖) ^ (2 * k) * ‖x - x'‖ ^ (-(2 : ℝ)) := by
  by_cases hxx : x - x' = 0
  · have hx : x = x' := sub_eq_zero.mp hxx
    subst hx
    simp [rieszKernel_zero, Real.zero_rpow]
  have hr : 0 < ‖x - x'‖ := norm_pos_iff.mpr hxx
  have hcs := mxk_c_diff_bound hc hbd x x'
  have hb := mxk_rieszKernel_two_norm hxx
  set r := ‖x - x'‖ with hrdef
  set M := C * (1 + ‖x‖ + ‖x'‖) ^ k with hM
  have hM0 : 0 ≤ M := by
    have : (0 : ℝ) ≤ (1 + ‖x‖ + ‖x'‖) ^ k := by positivity
    positivity
  have hinner : (⟪c x - c x', rieszKernel 2 (x - x')⟫_ℝ) ^ 2 ≤
      (‖c x - c x'‖ * ‖rieszKernel 2 (x - x')‖) ^ 2 := by
    calc (⟪c x - c x', rieszKernel 2 (x - x')⟫_ℝ) ^ 2
        = |⟪c x - c x', rieszKernel 2 (x - x')⟫_ℝ| ^ 2 := (sq_abs _).symm
      _ ≤ (‖c x - c x'‖ * ‖rieszKernel 2 (x - x')‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  have hr2 : r ^ 2 * (r ^ (-(2 : ℝ))) ^ 2 = r ^ (-(2 : ℝ)) := by
    rw [Real.rpow_neg hr.le, Real.rpow_two]
    field_simp
  calc (⟪c x - c x', rieszKernel 2 (x - x')⟫_ℝ) ^ 2
      ≤ (‖c x - c x'‖ * ‖rieszKernel 2 (x - x')‖) ^ 2 := hinner
    _ ≤ ((M * r) * r ^ (-(2 : ℝ))) ^ 2 := by
        rw [hb]
        gcongr
    _ = C ^ 2 * (1 + ‖x‖ + ‖x'‖) ^ (2 * k) * r ^ (-(2 : ℝ)) := by
        have e : ((M * r) * r ^ (-(2 : ℝ))) ^ 2 = M ^ 2 * (r ^ 2 * (r ^ (-(2 : ℝ))) ^ 2) := by
          ring
        rw [e, hr2, hM, mul_pow, ← pow_mul, mul_comm k 2]

end ProofsB.Mxw
end RieszChaos
