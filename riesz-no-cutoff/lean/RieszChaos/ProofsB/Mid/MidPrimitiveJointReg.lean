module
public import RieszChaos.ProofsB.IndDT01
public import RieszChaos.ProofsB.MshC1
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
/-- Joint time/phase C¹ regularity of the actual triangular primitive,
using the checked M4 theorem and the actual shell kernel, not an
extra M3 hypothesis. -/
theorem mid_primitive_joint_reg {α T h r : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) (hr : 0<r) (hh : 0<h) :
    ContDiffOn ℝ 1 (fun q : ℝ×Phase×Phase=>shlP T h α χ r f Φ q.1 q.2.1 q.2.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase×Phase))) := by
  exact msh_micTri_contDiffOn hα hb hframe hh (msh_shell_continuousOn hα hb hχ hr)
    (fun t ht w=>msh_shell_differentiableAt hα hb hχ hr ht w) (msh_shell_fderiv_continuousOn hα hb hχ hr)
end RieszChaos.ProofsB
