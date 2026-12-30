module

public import RieszChaos.ProofsB.InfoData.PerturbDerivativeInterpolation
public import RieszChaos.ProofsB.Centering

/-! # Uniform velocity-score continuity from a small log-density difference -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Metric

/-- The reference-quotient argument uses only the spatial smoothness
of each profile, not differentiability of a nonlinear solution map
into a space of velocity gradients. -/
theorem infoGram_log_quotient_velocity_continuity {f g : ℝ→Phase→ℝ}
    {t r ε H : ℝ} (z : Phase) (hr : 0 < r) (hε : 0 ≤ ε) (hH : 0 ≤ H)
    (hf : 0 < f t z) (hg : 0 < g t z)
    (hd₁ : ∀ v∈closedBall z.2 r,DifferentiableAt ℝ (fun v=>Real.log (g t (z.1,v))) v)
    (hd₀ : ∀ v∈closedBall z.2 r,DifferentiableAt ℝ (fun v=>Real.log (f t (z.1,v))) v)
    (hvalue : ∀ v∈closedBall z.2 r,|Real.log (g t (z.1,v))-Real.log (f t (z.1,v))| ≤ ε)
    (hgrad : let J := fun v : Pos=>Real.log (g t (z.1,v))-Real.log (f t (z.1,v))
      ∀ v∈closedBall z.2 r,‖fderiv ℝ J v-fderiv ℝ J z.2‖ ≤ H*‖v-z.2‖) :
    ‖velocityScore g t z-velocityScore f t z‖ ≤ 2*ε/r+H*r := by
  let A (v : Pos) := Real.log (g t (z.1,v))
  let B (v : Pos) := Real.log (f t (z.1,v))
  let J (v : Pos) := A v-B v
  have hz : z.2∈closedBall z.2 r := mem_closedBall_self hr.le
  have hJf : fderiv ℝ J z.2 = fderiv ℝ A z.2-fderiv ℝ B z.2 :=
    (((hd₁ _ hz).hasFDerivAt).sub (hd₀ _ hz).hasFDerivAt).fderiv
  have hJg : gradient J z.2=velocityScore g t z-velocityScore f t z := by
    unfold velocityScore
    rw [if_neg hf.ne',if_neg hg.ne']
    change gradient J z.2=gradient A z.2-gradient B z.2
    unfold gradient
    rw [hJf,map_sub]
  rw [← hJg,m10_norm_gradient_eq]
  exact w1_derivative_interpolation hr hε hH (g:=J)
    (fun v hv=>(hd₁ v hv).sub (hd₀ v hv))
    (fun v hv=>by simpa only [J,A,B,Real.norm_eq_abs] using hvalue v hv) hgrad

end RieszChaos.ProofsB
