module

public import RieszChaos.ProofsB.SoftReverse.SdoDefs
public import RieszChaos.ProofsB.SoftReverse.SdyDefs
public import RieszChaos.ProofsB.SoftReverse.SofInput

/-! # The choice of the kernels `A` and the mean term `a` of the forward input (prefix `sdwf_`) -/

@[expose] public section
set_option autoImplicit false

namespace RieszChaos.ProofsB

open MeasureTheory Set
open RieszChaos RieszChaos.ProofsB.SoftUniform

/-- The two-point kernel `A_t = -P_{0,t}`. -/
noncomputable def sdwf_A {C d T : ℝ} {μ : Measure Phase} {W : ℝ → Phase → Phase → ℝ}
    (O : SdyOps C d T μ W) (t : ℝ) (z w : Phase) : ℝ :=
  -O.P 0 t z w

/-- The mean term `a_t = m(A_t)`. -/
noncomputable def sdwf_a {C d T : ℝ} {μ : Measure Phase} {W : ℝ → Phase → Phase → ℝ}
    (O : SdyOps C d T μ W) (t : ℝ) : ℝ :=
  RieszChaos.m (A_t_R O.U t)

end RieszChaos.ProofsB
