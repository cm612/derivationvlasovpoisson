module

public import RieszChaos.ProofsB.MaxwellLayer.MxkD2
public import RieszChaos.ProofsB.MaxwellLayer.MxkC1
public import RieszChaos.ProofsB.MaxwellLayer.MxkY
public import RieszChaos.ProofsB.KernelGeometry

/-! # Parity and measurability of the velocity kernel `L = K + ∇Y` -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw

lemma mxk_Y_even (χ : ℝ → ℝ) (τ r : ℝ) (x : Pos) : Y χ τ r (-x) = Y χ τ r x := by
  unfold Y; rw [norm_neg]

lemma mxk_Y_hasFDerivAt {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    {y : Pos} (hy : y ≠ 0) :
    HasFDerivAt (Y χ τ r) (mxkAp χ τ r ‖y‖ • fderiv ℝ (fun x : Pos => ‖x‖) y) y := by
  have hs : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hY := mxk_mxkA_hasDerivAt hχ hτ hr hs
  have hdn : DifferentiableAt ℝ (fun x : Pos => ‖x‖) y :=
    ((contDiffAt_norm ℝ hy : ContDiffAt ℝ 1 (fun x : Pos => ‖x‖) y)).differentiableAt (by norm_num)
  have hcomp := hY.comp_hasFDerivAt y hdn.hasFDerivAt
  exact hcomp

lemma mxk_grad_zero {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {τ r : ℝ} (hr : 0 < r) (h2r : 2 * r ≤ τ) :
    gradient (Y χ τ r) 0 = 0 := by
  have hev : Y χ τ r =ᶠ[𝓝 (0 : Pos)] fun _ => (0 : ℝ) := by
    filter_upwards [Metric.ball_mem_nhds (0 : Pos) hr] with y hy
    exact mxk_Y_eq_zero hχ hr h2r (by rw [Metric.mem_ball, dist_zero_right] at hy; exact hy)
  have hf : fderiv ℝ (Y χ τ r) 0 = 0 := by
    rw [hev.fderiv_eq]; simp
  unfold gradient
  rw [hf, map_zero]

lemma mxk_gradient_odd {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    (h2r : 2 * r ≤ τ) (y : Pos) :
    gradient (Y χ τ r) (-y) = -gradient (Y χ τ r) y := by
  by_cases hy : y = 0
  · subst hy
    rw [neg_zero, mxk_grad_zero hχ hr h2r, neg_zero]
  · have hny : -y ≠ 0 := neg_ne_zero.mpr hy
    have hD := mxk_Y_hasFDerivAt hχ hτ hr hny
    have hDy : HasFDerivAt (Y χ τ r) (fderiv ℝ (Y χ τ r) (-y)) (-y) :=
      hD.differentiableAt.hasFDerivAt
    have hneg : HasFDerivAt (fun x : Pos => -x) (-ContinuousLinearMap.id ℝ Pos) y :=
      (hasFDerivAt_id y).neg
    have hcomp := hDy.comp y hneg
    have hfun : (Y χ τ r ∘ fun x : Pos => -x) = Y χ τ r := funext fun x => mxk_Y_even χ τ r x
    rw [hfun] at hcomp
    have heq : fderiv ℝ (Y χ τ r) y = -fderiv ℝ (Y χ τ r) (-y) := by
      rw [hcomp.fderiv]
      ext v
      simp
    unfold gradient
    rw [heq, map_neg, neg_neg]

end RieszChaos.ProofsB.Mxw
