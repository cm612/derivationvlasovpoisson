module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section
namespace RieszChaos.ProofsB
open Set Metric
open scoped ContDiff

/-- A quantitative derivative interpolation estimate on a ball,
used to pass bounded fourth jets to third derivatives of a locally
uniform limit. It is dimension independent: test arbitrary directions
and use the same step length in each one. -/
theorem w1_derivative_interpolation {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E→F} {x : E} {r ε H : ℝ} (hr : 0<r) (hε : 0≤ε) (hH : 0≤H)
    (hd : ∀ y∈closedBall x r,DifferentiableAt ℝ g y)
    (hvalue : ∀ y∈closedBall x r,‖g y‖≤ε)
    (hgrad : ∀ y∈closedBall x r,‖fderiv ℝ g y-fderiv ℝ g x‖≤H*‖y-x‖) :
    ‖fderiv ℝ g x‖≤2*ε/r+H*r := by
  have hx : x∈closedBall x r := mem_closedBall_self hr.le
  let q := fun y=>g y-fderiv ℝ g x y
  have hq (y : E) (hy : y∈closedBall x r) :
      HasFDerivAt q (fderiv ℝ g y-fderiv ℝ g x) y :=
    (hd y hy).hasFDerivAt.sub (fderiv ℝ g x).hasFDerivAt
  have hqb (y : E) (hy : y∈closedBall x r) : ‖fderiv ℝ q y‖≤H*r := by
    rw [(hq y hy).fderiv]
    exact (hgrad y hy).trans (mul_le_mul_of_nonneg_left
      (by simpa [Metric.mem_closedBall,dist_eq_norm] using hy) hH)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v=>?_
  by_cases hv : v=0
  · subst v; simp
  have hvp : 0<‖v‖ := norm_pos_iff.mpr hv
  let w := (r/‖v‖) • v
  have hw : ‖w‖=r := by
    unfold w
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hr hvp),div_mul_cancel₀ _ hvp.ne']
  have hxw : x+w∈closedBall x r := by simp [Metric.mem_closedBall,dist_eq_norm,hw]
  have hrem : ‖g (x+w)-g x-fderiv ℝ g x w‖≤H*r*r := by
    have h := (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy=>(hq y hy).differentiableAt) hqb hx hxw
    have he : q (x+w)-q x=g (x+w)-g x-fderiv ℝ g x w := by
      unfold q
      rw [map_add]
      abel
    rw [he,add_sub_cancel_left,hw] at h
    exact h
  have hsmall : ‖fderiv ℝ g x w‖≤2*ε+H*r*r := by
    have hdiff := norm_sub_le (g (x+w)) (g x)
    have h := norm_sub_le (g (x+w)-g x) (g (x+w)-g x-fderiv ℝ g x w)
    rw [sub_sub_cancel] at h
    linarith [hvalue _ hxw,hvalue x hx,hrem]
  unfold w at hsmall
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hr hvp)] at hsmall
  calc
    _ = ((r/‖v‖)*‖fderiv ℝ g x v‖)*(‖v‖/r) := by field_simp <;> ring
    _ ≤ (2*ε+H*r*r)*(‖v‖/r) := mul_le_mul_of_nonneg_right hsmall (by positivity)
    _ = _ := by field_simp <;> ring

end RieszChaos.ProofsB
