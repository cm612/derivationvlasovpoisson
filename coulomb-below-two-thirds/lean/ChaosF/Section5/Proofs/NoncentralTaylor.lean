module
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.Proofs
open Set

/-- Taylor remainder from a Hessian bound on the actual increment
ball, not a global bound on the entire phase space. -/
theorem nc_taylor_local {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : V→ℝ) (hF : ContDiff ℝ 2 F) {D R : ℝ}
    (hD : 0≤D) (hR : 0≤R) (h₂ : ∀ x,‖x‖≤R→‖iteratedFDeriv ℝ 2 F x‖≤D)
    (e : V) (he : ‖e‖≤R) :
    |F e-F 0-fderiv ℝ F 0 e|≤D*‖e‖^2 := by
  have hfd := (hF.fderiv_right (m:=1) (by norm_num)).differentiable (by norm_num)
  let S := Metric.closedBall (0:V) ‖e‖
  have hS (x : V) (hx : x∈S) : ‖x‖≤‖e‖ := by simpa [S,Metric.mem_closedBall,dist_eq_norm] using hx
  have h₂' (x : V) (hx : x∈S) : ‖fderiv ℝ (fderiv ℝ F) x‖≤D := by
    rw [←norm_iteratedFDeriv_one (f:=fderiv ℝ F),norm_iteratedFDeriv_fderiv]
    exact h₂ x ((hS x hx).trans he)
  have h0 : (0:V)∈S := by simp [S]
  have heS : e∈S := by simp [S,Metric.mem_closedBall,dist_eq_norm]
  have hdiff (x : V) (hx : x∈S) : ‖fderiv ℝ F x-fderiv ℝ F 0‖≤D*‖x‖ := by
    simpa only [sub_zero] using Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun u _=>hfd u) h₂' (convex_closedBall (0:V) ‖e‖) h0 hx
  have hbound (x : V) (hx : x∈S) : ‖fderiv ℝ F x-fderiv ℝ F 0‖≤D*‖e‖ :=
    (hdiff x hx).trans (mul_le_mul_of_nonneg_left (hS x hx) hD)
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le' (φ:=fderiv ℝ F 0)
    (fun z _=>hF.differentiable (by norm_num) z) hbound (convex_closedBall (0:V) _) h0 heS
  simpa only [sub_zero,Real.norm_eq_abs,pow_two,mul_assoc] using h

end ChaosF.Proofs
