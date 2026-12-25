module

public import ChaosF.Final.Proofs.ThdDefs
public import ChaosF.Final.Proofs.ThbD

/-! # Thermal potential, K0: integrability of the singular weights against exponential bounds,
and the regularised kernel `(sqrt(‖y‖^2+ε^2))⁻¹` used in the integration by parts of K1. -/

@[expose] public section

namespace ChaosF.Thd

open MeasureTheory Set Filter Topology
open scoped ContDiff

lemma thd_exp_shift {c : ℝ} (hc : 0 ≤ c) (x y : Pos) :
    Real.exp (-(c * ‖x - y‖)) ≤ Real.exp (c * ‖x‖) * Real.exp (-(c * ‖y‖)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
    have := norm_sub_le x (x - y)
    rwa [sub_sub_cancel] at this
  nlinarith [mul_le_mul_of_nonneg_left h hc]

lemma thd_sing0_int {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : Pos => ‖y‖⁻¹ * Real.exp (-(c * ‖y‖))) := by
  have h := thb_sing_integrable (c := c) hc (α := 1) (by norm_num) (by norm_num) 0
  refine h.congr (Eventually.of_forall fun y => ?_)
  simp only [sub_zero, Real.rpow_neg_one, thb_w]

lemma thd_sq0_int {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : Pos => (‖y‖ ^ 2)⁻¹ * Real.exp (-(c * ‖y‖))) := by
  have h := thb_sing_integrable (c := c) hc (α := 2) (by norm_num) (by norm_num) 0
  refine h.congr (Eventually.of_forall fun y => ?_)
  simp only [sub_zero, thb_w]
  rw [Real.rpow_neg (norm_nonneg y), Real.rpow_two]

/-- `y ↦ ‖y‖⁻¹ exp(-c‖x-y‖)` is integrable (K0, weight `‖y‖⁻¹`). -/
lemma thd_inv_int {c : ℝ} (hc : 0 < c) (x : Pos) :
    Integrable (fun y : Pos => ‖y‖⁻¹ * Real.exp (-(c * ‖x - y‖))) := by
  refine ((thd_sing0_int hc).const_mul (Real.exp (c * ‖x‖))).mono' ?_ (Eventually.of_forall fun y => ?_)
  · exact (by fun_prop : Measurable fun y : Pos => ‖y‖⁻¹ * Real.exp (-(c * ‖x - y‖))).aestronglyMeasurable
  · have hinv : 0 ≤ ‖y‖⁻¹ := inv_nonneg.2 (norm_nonneg y)
    rw [Real.norm_of_nonneg (mul_nonneg hinv (Real.exp_pos _).le)]
    calc ‖y‖⁻¹ * Real.exp (-(c * ‖x - y‖))
        ≤ ‖y‖⁻¹ * (Real.exp (c * ‖x‖) * Real.exp (-(c * ‖y‖))) :=
          mul_le_mul_of_nonneg_left (thd_exp_shift hc.le x y) hinv
      _ = Real.exp (c * ‖x‖) * (‖y‖⁻¹ * Real.exp (-(c * ‖y‖))) := by ring

/-- `y ↦ ‖y‖⁻² exp(-c‖x-y‖)` is integrable (K0, weight `‖y‖⁻²`). -/
lemma thd_sq_int {c : ℝ} (hc : 0 < c) (x : Pos) :
    Integrable (fun y : Pos => (‖y‖ ^ 2)⁻¹ * Real.exp (-(c * ‖x - y‖))) := by
  refine ((thd_sq0_int hc).const_mul (Real.exp (c * ‖x‖))).mono' ?_ (Eventually.of_forall fun y => ?_)
  · exact (by fun_prop : Measurable fun y : Pos => (‖y‖ ^ 2)⁻¹ * Real.exp (-(c * ‖x - y‖))).aestronglyMeasurable
  · have hinv : 0 ≤ (‖y‖ ^ 2)⁻¹ := inv_nonneg.2 (sq_nonneg _)
    rw [Real.norm_of_nonneg (mul_nonneg hinv (Real.exp_pos _).le)]
    calc (‖y‖ ^ 2)⁻¹ * Real.exp (-(c * ‖x - y‖))
        ≤ (‖y‖ ^ 2)⁻¹ * (Real.exp (c * ‖x‖) * Real.exp (-(c * ‖y‖))) :=
          mul_le_mul_of_nonneg_left (thd_exp_shift hc.le x y) hinv
      _ = Real.exp (c * ‖x‖) * ((‖y‖ ^ 2)⁻¹ * Real.exp (-(c * ‖y‖))) := by ring

/-- `y ↦ exp(-c‖x-y‖)` is integrable. -/
lemma thd_shift_int {c : ℝ} (hc : 0 < c) (x : Pos) :
    Integrable (fun y : Pos => Real.exp (-(c * ‖x - y‖))) := by
  refine ((thb_w_integrable hc).const_mul (Real.exp (c * ‖x‖))).mono' ?_ (Eventually.of_forall fun y => ?_)
  · exact (by fun_prop : Measurable fun y : Pos => Real.exp (-(c * ‖x - y‖))).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have := thd_exp_shift hc.le x y
    simpa [thb_w, mul_comm] using this

/-! ### The regularised kernel -/

/-- The regularised kernel `g_ε(y) = (sqrt(‖y‖^2+ε^2))⁻¹`, a smooth approximation of `‖y‖⁻¹`. -/
noncomputable def thdReg (ε : ℝ) (y : Pos) : ℝ := (Real.sqrt (‖y‖ ^ 2 + ε ^ 2))⁻¹

lemma thdReg_sqrt_pos {ε : ℝ} (hε : 0 < ε) (y : Pos) : 0 < Real.sqrt (‖y‖ ^ 2 + ε ^ 2) :=
  Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hε 2))

lemma thdReg_nonneg (ε : ℝ) (y : Pos) : 0 ≤ thdReg ε y := inv_nonneg.2 (Real.sqrt_nonneg _)

lemma thdReg_le_eps_inv {ε : ℝ} (hε : 0 < ε) (y : Pos) : thdReg ε y ≤ ε⁻¹ := by
  unfold thdReg
  apply inv_anti₀ hε
  have h1 : Real.sqrt (ε ^ 2) ≤ Real.sqrt (‖y‖ ^ 2 + ε ^ 2) :=
    Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖y‖])
  rwa [Real.sqrt_sq hε.le] at h1

lemma thdReg_le_norm_inv (ε : ℝ) {y : Pos} (hy : y ≠ 0) : thdReg ε y ≤ ‖y‖⁻¹ := by
  unfold thdReg
  have h1 : Real.sqrt (‖y‖ ^ 2) ≤ Real.sqrt (‖y‖ ^ 2 + ε ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])
  rw [Real.sqrt_sq (norm_nonneg y)] at h1
  exact inv_anti₀ (norm_pos_iff.2 hy) h1

lemma thdReg_hasFDerivAt {ε : ℝ} (hε : 0 < ε) (y : Pos) :
    HasFDerivAt (thdReg ε)
      ((-(Real.sqrt (‖y‖ ^ 2 + ε ^ 2) ^ 2)⁻¹) •
        ((1 / (2 * Real.sqrt (‖y‖ ^ 2 + ε ^ 2))) • (2 • innerSL ℝ y))) y := by
  have hq : HasFDerivAt (fun z : Pos => ‖z‖ ^ 2 + ε ^ 2) (2 • innerSL ℝ y) y :=
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt.add_const _
  have hs := hq.sqrt (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hε 2)).ne'
  exact (hasDerivAt_inv (thdReg_sqrt_pos hε y).ne').comp_hasFDerivAt y hs

lemma thdReg_fderiv_apply {ε : ℝ} (hε : 0 < ε) (y e : Pos) :
    fderiv ℝ (thdReg ε) y e = -(inner ℝ y e) / Real.sqrt (‖y‖ ^ 2 + ε ^ 2) ^ 3 := by
  rw [(thdReg_hasFDerivAt hε y).fderiv]
  have hs := thdReg_sqrt_pos hε y
  simp [innerSL_apply_apply]
  field_simp

/-- The derivative of the regularised kernel is bounded by `‖e‖ ε⁻²`, uniformly in `y`. -/
lemma thdReg_fderiv_le_eps {ε : ℝ} (hε : 0 < ε) (y e : Pos) :
    ‖fderiv ℝ (thdReg ε) y e‖ ≤ ‖e‖ * (ε ^ 2)⁻¹ := by
  have hs := thdReg_sqrt_pos hε y
  have hns : ‖y‖ ≤ Real.sqrt (‖y‖ ^ 2 + ε ^ 2) := by
    have h1 : Real.sqrt (‖y‖ ^ 2) ≤ Real.sqrt (‖y‖ ^ 2 + ε ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])
    rwa [Real.sqrt_sq (norm_nonneg y)] at h1
  have hεs : ε ^ 2 ≤ Real.sqrt (‖y‖ ^ 2 + ε ^ 2) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg ‖y‖]
  have h1 : ‖inner ℝ y e‖ ≤ Real.sqrt (‖y‖ ^ 2 + ε ^ 2) * ‖e‖ :=
    (norm_inner_le_norm y e).trans (mul_le_mul_of_nonneg_right hns (norm_nonneg e))
  rw [thdReg_fderiv_apply hε, norm_div, norm_neg, Real.norm_of_nonneg (pow_nonneg hs.le 3)]
  calc ‖inner ℝ y e‖ / Real.sqrt (‖y‖ ^ 2 + ε ^ 2) ^ 3
      ≤ (Real.sqrt (‖y‖ ^ 2 + ε ^ 2) * ‖e‖) / Real.sqrt (‖y‖ ^ 2 + ε ^ 2) ^ 3 :=
        div_le_div₀ (mul_nonneg hs.le (norm_nonneg e)) h1 (pow_pos hs 3) le_rfl
    _ = ‖e‖ / Real.sqrt (‖y‖ ^ 2 + ε ^ 2) ^ 2 := by field_simp
    _ ≤ ‖e‖ / ε ^ 2 := div_le_div₀ (norm_nonneg e) le_rfl (pow_pos hε 2) hεs
    _ = ‖e‖ * (ε ^ 2)⁻¹ := by ring

/-- The derivative of the regularised kernel is bounded by `‖e‖ ‖y‖⁻²` (`ε`-uniform). -/
lemma thdReg_fderiv_le_sq {ε : ℝ} (hε : 0 < ε) (y e : Pos) :
    ‖fderiv ℝ (thdReg ε) y e‖ ≤ ‖e‖ * (‖y‖ ^ 2)⁻¹ := by
  by_cases hy : y = 0
  · subst hy
    simp [thdReg_fderiv_apply hε]
  have hs := thdReg_sqrt_pos hε y
  have hny : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hns : ‖y‖ ≤ Real.sqrt (‖y‖ ^ 2 + ε ^ 2) := by
    have h1 : Real.sqrt (‖y‖ ^ 2) ≤ Real.sqrt (‖y‖ ^ 2 + ε ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])
    rwa [Real.sqrt_sq (norm_nonneg y)] at h1
  have hcube : ‖y‖ ^ 3 ≤ Real.sqrt (‖y‖ ^ 2 + ε ^ 2) ^ 3 := pow_le_pow_left₀ hny.le hns 3
  rw [thdReg_fderiv_apply hε, norm_div, norm_neg, Real.norm_of_nonneg (pow_nonneg hs.le 3)]
  calc ‖inner ℝ y e‖ / Real.sqrt (‖y‖ ^ 2 + ε ^ 2) ^ 3
      ≤ (‖y‖ * ‖e‖) / ‖y‖ ^ 3 :=
        div_le_div₀ (mul_nonneg (norm_nonneg y) (norm_nonneg e)) (norm_inner_le_norm y e)
          (pow_pos hny 3) hcube
    _ = ‖e‖ * (‖y‖ ^ 2)⁻¹ := by field_simp

/-- The regularisation parameters `ε_n = 1/(n+1)`. -/
noncomputable def thdEps (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma thdEps_pos (n : ℕ) : 0 < thdEps n := by unfold thdEps; positivity

lemma thdEps_tendsto : Tendsto thdEps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

lemma thdReg_tendsto {y : Pos} (hy : y ≠ 0) :
    Tendsto (fun n => thdReg (thdEps n) y) atTop (𝓝 ‖y‖⁻¹) := by
  have hc : Continuous (fun ε : ℝ => thdReg ε y) := by
    unfold thdReg
    refine Continuous.inv₀ (by fun_prop) (fun ε => ?_)
    exact (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.2 hy) 2) (sq_nonneg ε))).ne'
  have h0 : thdReg 0 y = ‖y‖⁻¹ := by
    unfold thdReg
    simp [Real.sqrt_sq (norm_nonneg y)]
  have := (hc.tendsto 0).comp thdEps_tendsto
  rw [← h0]
  exact this

lemma thdReg_fderiv_tendsto {y : Pos} (hy : y ≠ 0) (e : Pos) :
    Tendsto (fun n => fderiv ℝ (thdReg (thdEps n)) y e) atTop
      (𝓝 (-(inner ℝ y e) / ‖y‖ ^ 3)) := by
  have hc : Continuous (fun ε : ℝ => -(inner ℝ y e) / Real.sqrt (‖y‖ ^ 2 + ε ^ 2) ^ 3) := by
    refine Continuous.div continuous_const (by fun_prop) (fun ε => ?_)
    exact pow_ne_zero _ (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.2 hy) 2) (sq_nonneg ε))).ne'
  have h0 : -(inner ℝ y e) / Real.sqrt (‖y‖ ^ 2 + (0:ℝ) ^ 2) ^ 3 = -(inner ℝ y e) / ‖y‖ ^ 3 := by
    simp [Real.sqrt_sq (norm_nonneg y)]
  have := (hc.tendsto 0).comp thdEps_tendsto
  rw [← h0]
  refine this.congr (fun n => ?_)
  simp only [Function.comp]
  rw [thdReg_fderiv_apply (thdEps_pos n)]

end ChaosF.Thd
