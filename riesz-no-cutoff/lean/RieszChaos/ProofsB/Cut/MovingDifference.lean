module

public import RieszChaos.ProofsB.Cut.MovingRules
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter Topology Metric

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem cut_param_difference {g : X → Y} {H : ℝ} (hH : 0 ≤ H) (hd : Differentiable ℝ g)
    (hl : ∀ x y, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ H * ‖x - y‖) (x h : X) :
    ‖g (x + h) - g x - fderiv ℝ g x h‖ ≤ H * ‖h‖ * ‖h‖ := by
  let f : X → Y := fun y => g y - fderiv ℝ g x y
  have hf (y) : HasFDerivAt f (fderiv ℝ g y - fderiv ℝ g x) y :=
    (hd y).hasFDerivAt.sub (fderiv ℝ g x).hasFDerivAt
  have hb (y) (hy : y ∈ closedBall x ‖h‖) : ‖fderiv ℝ f y‖ ≤ H * ‖h‖ := by
    rw [(hf y).fderiv]
    exact (hl y x).trans (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hy) hH)
  have hh := (convex_closedBall x ‖h‖).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => (hf y).differentiableAt) hb (mem_closedBall_self (norm_nonneg _))
    (show x + h ∈ closedBall x ‖h‖ by simp)
  simp only [f,map_add,add_sub_cancel_left] at hh
  rwa [show g (x+h) - g x - fderiv ℝ g x h =
    g (x+h) - (fderiv ℝ g x x + fderiv ℝ g x h) - (g x - fderiv ℝ g x x) by abel]

theorem cut_param_derivative [FiniteDimensional ℝ X] {f : ℝ → X → Y}
    (hc : Continuous (Function.uncurry f)) (hd : ∀ t, Differentiable ℝ (f t))
    {H : ℝ} (hH : 0 ≤ H)
    (hl : ∀ t x y, ‖fderiv ℝ (f t) x - fderiv ℝ (f t) y‖ ≤ H * ‖x - y‖) :
    Continuous (fun p : ℝ × X => fderiv ℝ (f p.1) p.2) := by
  apply continuous_clm_apply.mpr
  intro v
  let a (n : ℕ) := 1 / ((n:ℝ)+1)
  have ha (n) : 0 < a n := by unfold a; positivity
  let q (n : ℕ) (p : ℝ × X) := (a n)⁻¹ • (f p.1 (p.2 + a n • v) - f p.1 p.2)
  have hq (n) : Continuous (q n) := continuous_const.smul
    ((hc.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))).sub hc)
  have hu : TendstoUniformly q (fun p : ℝ × X => fderiv ℝ (f p.1) p.2 v) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hlim : Tendsto (fun n => a n * (H * ‖v‖^2)) atTop (𝓝 0) := by
      simpa [a] using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (H * ‖v‖^2)
    filter_upwards [(tendsto_order.mp hlim).2 ε hε] with n hn p
    have hp := ha n
    have hb := cut_param_difference hH (hd p.1) (hl p.1) p.2 (a n • v)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp,map_smul] at hb
    rw [dist_comm,dist_eq_norm]
    have he : q n p - fderiv ℝ (f p.1) p.2 v = (a n)⁻¹ •
        (f p.1 (p.2 + a n • v) - f p.1 p.2 - a n • fderiv ℝ (f p.1) p.2 v) := by
      simp only [q,smul_sub,smul_smul,inv_mul_cancel₀ hp.ne',one_smul]
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb (by positivity)) ?_
    convert hn using 1
    field_simp
  exact hu.continuous (Frequently.of_forall hq)

end RieszChaos.ProofsB
