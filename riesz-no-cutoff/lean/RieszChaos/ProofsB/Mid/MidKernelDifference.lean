module

public import RieszChaos.ProofsB.Mid.MidKernelLocal

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs Set
set_option backward.isDefEq.respectTransparency false

/-- Local finite difference with an enlarged inner radius, uniform in
the regularisation scale. This avoids differentiating the flow in the
common-shift parameter and is valid even across a cutoff transition. -/
theorem mid_regKernel_local_difference {α : ℝ} (hα : 1<α) {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ D : ℝ,0≤D ∧ ∀ c r : ℝ,0<c→c≤r→∀ x y : Pos,‖y-x‖≤c/2→
      ‖regularisedKernel α χ r y-regularisedKernel α χ r x‖≤
        if c/2≤‖x‖ then D*‖x‖^(-(1+α))*‖y-x‖ else 0 := by
  obtain ⟨D,hD,H⟩ := mid_regKernel_deriv_local hα hχ
  refine ⟨D*2^(1+α),by positivity,?_⟩
  intro c r hc hcr x y hxy
  have hr : 0<r := hc.trans_le hcr
  split_ifs with hx
  · have hx0 : 0<‖x‖ := by linarith
    have hd (z : Pos) (_ : z∈Metric.closedBall x (c/2)) :
      DifferentiableAt ℝ (regularisedKernel α χ r) z :=
      (rk_regKernel_contDiff hα hχ hr).differentiable one_ne_zero z
    have hb (z : Pos) (hz : z∈Metric.closedBall x (c/2)) :
        ‖fderiv ℝ (regularisedKernel α χ r) z‖≤D*2^(1+α)*‖x‖^(-(1+α)) := by
      have hz' : ‖z-x‖≤c/2 := by simpa [Metric.mem_closedBall,dist_eq_norm] using hz
      have hz'' : ‖x‖≤‖z‖+c/2 := by
        have hh := norm_sub_le z (z-x)
        rw [sub_sub_cancel] at hh
        linarith
      refine (H r hr z).trans ?_
      split_ifs with hz0
      · have hcomp : ‖x‖/2≤‖z‖ := by linarith
        have hh := Real.rpow_le_rpow_of_nonpos (show 0<‖x‖/2 by positivity) hcomp (show -(1+α)≤0 by linarith)
        rw [Real.div_rpow hx0.le (by norm_num : 0≤(2:ℝ)),Real.rpow_neg (by norm_num : 0≤(2:ℝ)),div_inv_eq_mul] at hh
        exact (mul_le_mul_of_nonneg_left hh hD).trans_eq (by ring)
      · positivity
    exact (convex_closedBall x (c/2)).norm_image_sub_le_of_norm_fderiv_le hd hb
      (Metric.mem_closedBall_self (by positivity)) (by simpa [Metric.mem_closedBall,dist_eq_norm] using hxy)
  · have hy : ‖y‖≤r := by
      have hh := norm_add_le (y-x) x
      rw [sub_add_cancel] at hh
      linarith
    rw [rk_regKernel_eq_zero_of_norm_le hχ hr hy,rk_regKernel_eq_zero_of_norm_le hχ hr (by linarith),sub_self,norm_zero]

end RieszChaos.ProofsB
