module

public import RieszChaos.ProofsB.Mid.MidRawVelocityDerivative

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Set
set_option backward.isDefEq.respectTransparency false

/-- True antisymmetry of the raw annular kernel, before centering. -/
theorem mid_raw_kernel_antisymm (α : ℝ) (χ : ℝ→ℝ) (B c ν : ℝ) (Φ : ℝ→ℝ→Phase→Phase)
    (r s : ℝ) (p q : Phase) :
    rawKernel α χ B c ν Φ r s q p= -rawKernel α χ B c ν Φ r s p q := by
  unfold rawKernel cutFactor relPos relVel
  rw [show position (Φ r s q)-position (Φ r s p)= -(position (Φ r s p)-position (Φ r s q)) by abel,
    show velocity (Φ r s q)-velocity (Φ r s p)= -(velocity (Φ r s p)-velocity (Φ r s q)) by abel]
  rw [norm_neg,norm_neg,rieszKernel_neg,smul_neg]

/-- Norm of the second starting-velocity derivative equals the
first-starting-velocity derivative with reversed labels; the exact
localized left derivative estimate applies without another variation
argument. -/
theorem mid_raw_velocity_derivative_right_norm (α : ℝ) (χ : ℝ→ℝ) (B c ν : ℝ)
    (Φ : ℝ→ℝ→Phase→Phase) (r s : ℝ) (p : Phase) (x v : Pos) :
    ‖fderiv ℝ (fun w : Pos=>rawKernel α χ B c ν Φ r s p (x,w)) v‖=
    ‖fderiv ℝ (fun w : Pos=>rawKernel α χ B c ν Φ r s (x,w) p) v‖ := by
  have he : (fun w : Pos=>rawKernel α χ B c ν Φ r s p (x,w))=
      (fun w : Pos=>-rawKernel α χ B c ν Φ r s (x,w) p) :=
    funext (fun w=>mid_raw_kernel_antisymm α χ B c ν Φ r s (x,w) p)
  rw [he]
  change ‖fderiv ℝ (-(fun w : Pos=>rawKernel α χ B c ν Φ r s (x,w) p)) v‖=_
  rw [fderiv_neg]
  exact norm_neg _

end RieszChaos.ProofsB
