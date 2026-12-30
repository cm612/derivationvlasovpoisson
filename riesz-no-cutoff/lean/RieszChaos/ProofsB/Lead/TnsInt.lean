module

public import RieszChaos.ProofsB.Lead.TnsGauss5

@[expose] public section
open MeasureTheory Set Real
namespace RieszChaos.ProofsB

lemma tns_rpow_m2 {u : ℝ} (hu : 0 ≤ u) : u ^ (-2 : ℝ) = (u ^ 2)⁻¹ := by
  rw [Real.rpow_neg hu, Real.rpow_two]

lemma tns_rpow_m2_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ u ^ (-2 : ℝ) :=
  Real.rpow_nonneg hu _

lemma tns_key_ineq {x z d : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (hd : 0 < d) (hxz : d ≤ x + z) :
    x ^ (-2 : ℝ) * z ^ (-2 : ℝ)
      ≤ 8 * (x ^ (-2 : ℝ) * (x + d) ^ (-2 : ℝ) + z ^ (-2 : ℝ) * (z + d) ^ (-2 : ℝ)) := by
  have hxd : 0 ≤ x + d := by linarith
  have hzd : 0 ≤ z + d := by linarith
  have P1 := mul_nonneg (tns_rpow_m2_nonneg hx) (tns_rpow_m2_nonneg hxd)
  have P2 := mul_nonneg (tns_rpow_m2_nonneg hz) (tns_rpow_m2_nonneg hzd)
  rcases hx.eq_or_lt with rfl | hx'
  · have h0 : (0 : ℝ) ^ (-2 : ℝ) = 0 := Real.zero_rpow (by norm_num)
    rw [h0, zero_mul]
    linarith
  rcases hz.eq_or_lt with rfl | hz'
  · have h0 : (0 : ℝ) ^ (-2 : ℝ) = 0 := Real.zero_rpow (by norm_num)
    rw [h0, mul_zero]
    linarith
  rw [tns_rpow_m2 hx, tns_rpow_m2 hz, tns_rpow_m2 hxd, tns_rpow_m2 hzd]
  have hS : 0 < x + z := by linarith
  have s1 : (x ^ 2)⁻¹ * (z ^ 2)⁻¹ ≤ 2 * ((x + z) ^ 2)⁻¹ * ((x ^ 2)⁻¹ + (z ^ 2)⁻¹) := by
    rw [← sub_nonneg]
    have e : 2 * ((x + z) ^ 2)⁻¹ * ((x ^ 2)⁻¹ + (z ^ 2)⁻¹) - (x ^ 2)⁻¹ * (z ^ 2)⁻¹
        = (2 * (x ^ 2 + z ^ 2) - (x + z) ^ 2) / ((x + z) ^ 2 * x ^ 2 * z ^ 2) := by
      field_simp
      ring
    rw [e]
    apply div_nonneg
    · nlinarith [sq_nonneg (x - z)]
    · positivity
  have s2 : ((x + z) ^ 2)⁻¹ ≤ 4 * ((x + d) ^ 2)⁻¹ := by
    rw [← sub_nonneg]
    have e : 4 * ((x + d) ^ 2)⁻¹ - ((x + z) ^ 2)⁻¹
        = (4 * (x + z) ^ 2 - (x + d) ^ 2) / ((x + d) ^ 2 * (x + z) ^ 2) := by
      field_simp
    rw [e]
    apply div_nonneg
    · nlinarith
    · positivity
  have s2' : ((x + z) ^ 2)⁻¹ ≤ 4 * ((z + d) ^ 2)⁻¹ := by
    rw [← sub_nonneg]
    have e : 4 * ((z + d) ^ 2)⁻¹ - ((x + z) ^ 2)⁻¹
        = (4 * (x + z) ^ 2 - (z + d) ^ 2) / ((z + d) ^ 2 * (x + z) ^ 2) := by
      field_simp
    rw [e]
    apply div_nonneg
    · nlinarith
    · positivity
  have t1 := mul_le_mul_of_nonneg_right s2 (inv_nonneg.2 (sq_nonneg x))
  have t2 := mul_le_mul_of_nonneg_right s2' (inv_nonneg.2 (sq_nonneg z))
  nlinarith [s1, t1, t2]

lemma tns_K_norm_le (y : EuclideanSpace ℝ (Fin 3)) :
    ‖rieszKernel 2 y‖ ≤ ‖y‖ ^ (-2 : ℝ) := by
  by_cases hy : y = 0
  · subst hy
    have h0 : (0 : ℝ) ^ (-2 : ℝ) = 0 := Real.zero_rpow (by norm_num)
    simp [rieszKernel_zero, h0]
  · rw [rieszKernel_of_ne_zero 2 hy, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    rw [← Real.rpow_add_one hn]
    norm_num

lemma tns_K_meas : Measurable (fun y : EuclideanSpace ℝ (Fin 3) => rieszKernel 2 y) := by
  unfold rieszKernel
  exact Measurable.ite (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin 3)))
    measurable_const (by fun_prop)

lemma tns_one_add_int :
    Integrable (fun y : EuclideanSpace ℝ (Fin 3) => (1 + ‖y‖ ^ 2) ^ (-2 : ℝ)) := by
  have h := integrable_rpow_neg_one_add_norm_sq (μ := volume) (E := EuclideanSpace ℝ (Fin 3))
    (r := 4) (by rw [finrank_euclideanSpace_fin]; norm_num)
  convert h using 3
  norm_num

/-- Pointwise bound for the tail of `t^{-2}(t+d)^{-2}`. -/
lemma tns_tail_ineq {t d : ℝ} (hd : 0 < d) (ht : d ≤ t) :
    t ^ (-2 : ℝ) * (t + d) ^ (-2 : ℝ) ≤ (1 + d ^ (-2 : ℝ)) ^ 2 * (1 + t ^ 2) ^ (-2 : ℝ) := by
  have ht0 : 0 < t := lt_of_lt_of_le hd ht
  rw [tns_rpow_m2 ht0.le, tns_rpow_m2 (by linarith), tns_rpow_m2 hd.le,
    tns_rpow_m2 (by positivity)]
  have hA : 1 + t ^ 2 ≤ (1 + (d ^ 2)⁻¹) * t ^ 2 := by
    have h1 : 1 ≤ (d ^ 2)⁻¹ * t ^ 2 := by
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
      nlinarith
    nlinarith
  have h4 : (1 + t ^ 2) ^ 2 ≤ ((1 + (d ^ 2)⁻¹) * t ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hA 2
  have h5 : t ^ 2 * t ^ 2 ≤ t ^ 2 * (t + d) ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg t)
  rw [← sub_nonneg]
  have e : (1 + (d ^ 2)⁻¹) ^ 2 * ((1 + t ^ 2) ^ 2)⁻¹ - (t ^ 2)⁻¹ * ((t + d) ^ 2)⁻¹
      = ((1 + (d ^ 2)⁻¹) ^ 2 * (t ^ 2 * (t + d) ^ 2) - (1 + t ^ 2) ^ 2)
        / ((1 + t ^ 2) ^ 2 * (t ^ 2 * (t + d) ^ 2)) := by
    field_simp
  rw [e]
  apply div_nonneg
  · nlinarith [mul_le_mul_of_nonneg_left h5 (sq_nonneg (1 + (d ^ 2)⁻¹))]
  · positivity

lemma tns_F0_int {d : ℝ} (hd : 0 < d) :
    Integrable (fun y : EuclideanSpace ℝ (Fin 3) => ‖y‖ ^ (-2 : ℝ) * (‖y‖ + d) ^ (-2 : ℝ)) := by
  set G : EuclideanSpace ℝ (Fin 3) → ℝ := fun y => ‖y‖ ^ (-2 : ℝ) * (‖y‖ + d) ^ (-2 : ℝ)
    with hG
  have hmeas : AEStronglyMeasurable G volume := by
    apply Measurable.aestronglyMeasurable
    simp only [hG]; fun_prop
  have h1 : IntegrableOn G (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) d) := by
    refine integrableOn_ball_of_norm_le_rpow (C := d ^ (-2 : ℝ)) (α := 2) (r := d)
      ?_ ?_ ?_ hmeas
    · simp
    · rw [finrank_euclideanSpace_fin]; norm_num
    · refine Filter.Eventually.of_forall fun y => ?_
      have hy : 0 ≤ ‖y‖ := norm_nonneg y
      have hyd : 0 ≤ ‖y‖ + d := by linarith
      have hG0 : 0 ≤ G y := mul_nonneg (tns_rpow_m2_nonneg hy) (tns_rpow_m2_nonneg hyd)
      rw [Real.norm_of_nonneg hG0]
      simp only [hG]
      rw [tns_rpow_m2 hy, tns_rpow_m2 hyd, tns_rpow_m2 hd.le]
      have hB : ((‖y‖ + d) ^ 2)⁻¹ ≤ (d ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (by nlinarith)
      rw [mul_comm ((d ^ 2)⁻¹)]
      exact mul_le_mul_of_nonneg_left hB (inv_nonneg.2 (sq_nonneg _))
  have h2 : IntegrableOn G (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) d)ᶜ := by
    have hg := tns_one_add_int.const_mul ((1 + d ^ (-2 : ℝ)) ^ 2)
    refine Integrable.mono' (g := fun y : EuclideanSpace ℝ (Fin 3) =>
      (1 + d ^ (-2 : ℝ)) ^ 2 * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ)) hg.restrict hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
    have hy' : d ≤ ‖y‖ := by simpa [Metric.mem_ball, not_lt] using hy
    have hy0 : 0 ≤ ‖y‖ := norm_nonneg y
    have hyd : 0 ≤ ‖y‖ + d := by linarith
    simp only [hG]
    rw [Real.norm_of_nonneg (mul_nonneg (tns_rpow_m2_nonneg hy0) (tns_rpow_m2_nonneg hyd))]
    exact tns_tail_ineq hd hy'
  rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) d),
    integrableOn_union]
  exact ⟨h1, h2⟩

end RieszChaos.ProofsB
