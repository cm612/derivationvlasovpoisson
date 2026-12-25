module

public import RieszChaos.ProofsB.MshLag
public import RieszChaos.ProofsB.ShlDefs

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

/-- The actual triangular primitive is exactly centered under its
launch law in its second mark (checked M4 centering). -/
theorem mid_primitive_center_exact {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) {r h s : ℝ} (hr : 0<r) (hh : 0<h) (hs : s∈profileTimeInterval T)
    (i : Phase) : (∫ j,shlP T h α χ r f Φ s i j ∂(vlasovMeasure f s))=0 := by
  exact mic_tri_centre_first hbase.hT hframe hh
    (fun t ht=>msh_mass hbase hframe ht)
    (fun t ht w=>msh_shell_differentiableAt hα hbase hχ hr ht w)
    (fun t ht=>msh_shell_separatelyCentred hα hbase hχ hr ht) hs
    (fun z'=>msh_shell_hfub hα hbase hframe hχ hr hh hs z') i

end RieszChaos.ProofsB
