module

public import VPFPChaos.Tracking.Interface.X2
public import VPFPChaos.Tracking.X2.MartingaleGrad
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# X2: regularised compactly supported cutoffs for the square-root potentials

This file constructs globally `C^∞`, compactly supported functions on phase
configurations that agree with `sqrt (trkX2_H N J)` and
`sqrt (1 + trkX2_energyR N)` on separated bounded boxes.

* `trkX2_regInv ρ r` is smooth, equals `r⁻¹` for `r ≥ 2 ρ` and vanishes for
  `r ≤ ρ`;
* `trkX2_velReg M v` is smooth, equals `‖v‖²` for `‖v‖ ≤ M` and is constant
  `M²` on `‖v‖ ^ 2 ≥ 2 M ^ 2`;
* `trkX2_Hcut` / `trkX2_Ecut` multiply the square root of the regularised
  energy by a smooth bump equal to one on the box `‖x_i‖ ≤ R`, `‖v_i‖ ≤ M`,
  `‖x_i - x_j‖ ≥ 2 ρ`.

Each cut is `C^∞` with compact support, hence globally `IsC3b`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos.Tracking.Interface CoulombCutoff MeasureTheory Set Classical Filter Topology
open scoped NNReal ENNReal

/-! ### Smooth regularised Coulomb potential -/

/-- Smooth regularised inverse radius: `r⁻¹` for `r ≥ 2ρ`, `0` for `r ≤ ρ`. -/
noncomputable def trkX2_regInv (ρ r : ℝ) : ℝ :=
  Real.smoothTransition (r / ρ - 1) * r⁻¹

/-- On the separated range the regularised inverse equals the true inverse. -/
lemma trkX2_regInv_eq_inv {ρ r : ℝ} (hρ : 0 < ρ) (h : 2 * ρ ≤ r) :
    trkX2_regInv ρ r = r⁻¹ := by
  unfold trkX2_regInv
  have hle : 1 ≤ r / ρ - 1 := by
    rw [le_sub_iff_add_le, add_comm]
    exact (le_div_iff₀ hρ).2 (by linarith)
  rw [Real.smoothTransition.one_of_one_le hle, one_mul]

/-- Near the collision the regularised inverse vanishes. -/
lemma trkX2_regInv_eq_zero {ρ r : ℝ} (hρ : 0 < ρ) (h : r ≤ ρ) :
    trkX2_regInv ρ r = 0 := by
  unfold trkX2_regInv
  have hle : r / ρ - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_one hρ]
    exact h
  rw [Real.smoothTransition.zero_of_nonpos hle, zero_mul]

/-- The regularised inverse radius is nonnegative. -/
lemma trkX2_regInv_nonneg {ρ r : ℝ} (hρ : 0 < ρ) : 0 ≤ trkX2_regInv ρ r := by
  by_cases h : r ≤ ρ
  · rw [trkX2_regInv_eq_zero hρ h]
  · push Not at h
    unfold trkX2_regInv
    exact mul_nonneg (Real.smoothTransition.nonneg _) (inv_nonneg.mpr (by linarith))

/-- The regularised inverse radius is bounded by `1 / ρ`. -/
lemma trkX2_regInv_le {ρ r : ℝ} (hρ : 0 < ρ) : trkX2_regInv ρ r ≤ ρ⁻¹ := by
  by_cases h : r ≤ ρ
  · rw [trkX2_regInv_eq_zero hρ h]
    exact inv_nonneg.mpr hρ.le
  · push Not at h
    have hr : 0 < r := lt_of_lt_of_le hρ h.le
    unfold trkX2_regInv
    have htr : Real.smoothTransition (r / ρ - 1) ≤ 1 := Real.smoothTransition.le_one _
    have hinv : r⁻¹ ≤ ρ⁻¹ := inv_anti₀ hρ h.le
    calc Real.smoothTransition (r / ρ - 1) * r⁻¹ ≤ 1 * r⁻¹ := by
          exact mul_le_mul_of_nonneg_right htr (inv_nonneg.mpr hr.le)
      _ = r⁻¹ := one_mul _
      _ ≤ ρ⁻¹ := hinv

/-- Smoothness of the regularised inverse radius away from the origin. -/
lemma trkX2_regInv_contDiffAt {ρ r : ℝ} (hρ : 0 < ρ) (hr : r ≠ 0) {n : ℕ∞} :
    ContDiffAt ℝ n (fun r : ℝ => trkX2_regInv ρ r) r := by
  unfold trkX2_regInv
  have harg : ContDiffAt ℝ n (fun r : ℝ => r / ρ - 1) r :=
    (contDiffAt_id.div_const ρ).sub contDiffAt_const
  have h1 : ContDiffAt ℝ n (fun r : ℝ => Real.smoothTransition (r / ρ - 1)) r :=
    Real.smoothTransition.contDiffAt.comp r harg
  have h2 : ContDiffAt ℝ n (fun r : ℝ => r⁻¹) r := ContDiffAt.inv contDiffAt_id hr
  exact h1.mul h2

/-- The radial regularised potential `x ↦ trkX2_regInv ρ ‖x‖` is smooth on `Pos`. -/
lemma trkX2_regInv_norm_contDiff {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ∞} :
    ContDiff ℝ n (fun x : Pos => trkX2_regInv ρ ‖x‖) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    have heq : (fun y : Pos => trkX2_regInv ρ ‖y‖) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds (0 : Pos) hρ] with y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      exact trkX2_regInv_eq_zero hρ hy.le
    exact ContDiffAt.congr_of_eventuallyEq contDiffAt_const heq
  · have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hcomp : ContDiffAt ℝ n (fun r : ℝ => trkX2_regInv ρ r) ‖x‖ :=
      trkX2_regInv_contDiffAt hρ hxn
    exact hcomp.comp x (contDiffAt_norm ℝ hx)

/-! ### Smooth velocity truncation -/

/-- Smooth velocity regularisation: `‖v‖ ^ 2` for `‖v‖ ≤ M`, constant `M ^ 2`
for `‖v‖ ^ 2 ≥ 2 M ^ 2`. -/
noncomputable def trkX2_velReg (M : ℝ) (v : Pos) : ℝ :=
  M ^ 2 * (1 + (‖v‖ ^ 2 / M ^ 2 - 1) *
    Real.smoothTransition (2 - ‖v‖ ^ 2 / M ^ 2))

/-- On the ball of radius `M` the regularised kinetic energy is `‖v‖ ^ 2`. -/
lemma trkX2_velReg_eq_norm_sq {M : ℝ} (hM : M ≠ 0) {v : Pos} (hv : ‖v‖ ≤ M) :
    trkX2_velReg M v = ‖v‖ ^ 2 := by
  unfold trkX2_velReg
  have hM2pos : 0 < M ^ 2 := sq_pos_of_ne_zero hM
  have hM2 : M ^ 2 ≠ 0 := ne_of_gt hM2pos
  have hv0 : 0 ≤ ‖v‖ := norm_nonneg v
  have ht : ‖v‖ ^ 2 / M ^ 2 ≤ 1 := by
    rw [div_le_one hM2pos]
    nlinarith
  have htrans : Real.smoothTransition (2 - ‖v‖ ^ 2 / M ^ 2) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  rw [htrans, mul_one]
  field_simp [hM2]
  ring

/-- The regularised kinetic energy is nonnegative. -/
lemma trkX2_velReg_nonneg (M : ℝ) (v : Pos) : 0 ≤ trkX2_velReg M v := by
  unfold trkX2_velReg
  by_cases hM : M = 0
  · subst hM
    simp
  · have hM2pos : 0 < M ^ 2 := sq_pos_of_ne_zero hM
    have ht : 0 ≤ ‖v‖ ^ 2 / M ^ 2 := by positivity
    have hinners : 0 ≤ 1 + (‖v‖ ^ 2 / M ^ 2 - 1) *
        Real.smoothTransition (2 - ‖v‖ ^ 2 / M ^ 2) := by
      by_cases h1 : ‖v‖ ^ 2 / M ^ 2 ≤ 1
      · have htr : Real.smoothTransition (2 - ‖v‖ ^ 2 / M ^ 2) = 1 :=
          Real.smoothTransition.one_of_one_le (by linarith)
        rw [htr, mul_one]
        linarith
      · push Not at h1
        have htr0 : 0 ≤ Real.smoothTransition (2 - ‖v‖ ^ 2 / M ^ 2) :=
          Real.smoothTransition.nonneg _
        nlinarith
    exact mul_nonneg hM2pos.le hinners

/-- The smooth velocity regularisation is `C^∞`. -/
lemma trkX2_velReg_contDiff (M : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (fun v : Pos => trkX2_velReg M v) := by
  unfold trkX2_velReg
  have ht : ContDiff ℝ n (fun v : Pos => ‖v‖ ^ 2 / M ^ 2) :=
    (contDiff_norm_sq ℝ).div_const _
  have harg : ContDiff ℝ n (fun v : Pos => 2 - ‖v‖ ^ 2 / M ^ 2) :=
    contDiff_const.sub ht
  have htr : ContDiff ℝ n (fun v : Pos => Real.smoothTransition (2 - ‖v‖ ^ 2 / M ^ 2)) :=
    Real.smoothTransition.contDiff.comp harg
  have hinner : ContDiff ℝ n (fun v : Pos =>
      1 + (‖v‖ ^ 2 / M ^ 2 - 1) * Real.smoothTransition (2 - ‖v‖ ^ 2 / M ^ 2)) :=
    contDiff_const.add ((ht.sub contDiff_const).mul htr)
  exact contDiff_const.mul hinner

end VPFPChaos.Tracking.X2
