module

public import RieszChaos.ProofsB.Mid.MidImpulseVelocityDiff
public import RieszChaos.ProofsB.Mid.MidRawVelocityDerivativeRight

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
open scoped Interval
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000

/-- The second-mark derivative of the actual centered annulus is the
negative of the first-mark raw derivative at reversed labels.
Centering is independent of the second mark. -/
theorem mid_centered_second_velocity_derivative {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : 1<α) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) {s r c B ν : ℝ}
    (hs : s∈profileTimeInterval T) (hr : r∈profileTimeInterval T) (hc : 0<c) (hcB : c≤B) (hν : 0<ν)
    (p : Phase) (x v : Pos) :
    HasFDerivAt (fun w : Pos=>centredKernel α f χ B c ν Φ r s p (x,w))
      (-fderiv ℝ (fun w : Pos=>rawKernel α χ B c ν Φ r s (x,w) p) v) v := by
  have hD := mid_raw_velocity_differentiable hα hframe hχ hs hr hc hcB hν x p v
  have he : (fun w : Pos=>centredKernel α f χ B c ν Φ r s p (x,w))=
      fun w=>-rawKernel α χ B c ν Φ r s (x,w) p-centring α f χ B c ν Φ r s p :=
    funext (fun w=>by unfold centredKernel; rw [mid_raw_kernel_antisymm])
  rw [he]
  exact hD.hasFDerivAt.neg.sub_const _

end RieszChaos.ProofsB
