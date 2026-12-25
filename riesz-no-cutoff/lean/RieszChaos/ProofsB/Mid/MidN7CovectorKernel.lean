module
public import RieszChaos.ProofsB.Mid.MidRieszObservableRows
public import RieszChaos.ProofsB.Mid.MidOuterKernelJoint
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
/-- Exact identification of the physical N7 vector kernel with the
covector expression from the primitive derivative. -/
theorem mid_N7_covector_kernel (N : ℕ) (A F : Phase→Phase→Pos) (g : Phase→Phase→(Pos→L[ℝ]ℝ))
    (sourceJ : Bool) (i j k m : Phase) :
    midOuterKernel N A (fun i j=>midRieszCLM (g i j)) F sourceJ i j k m =
      (g (i.1,i.2+(N:ℝ)⁻¹•A i k) j-g i j) (F (if sourceJ then j else i) m) := by
  unfold midOuterKernel
  rw [inner_sub_left,mid_riesz_apply,mid_riesz_apply]
  rfl
end RieszChaos.ProofsB
