module

public import RieszChaos.ProofsB.Mid.MidDriftCenterOfKernel

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

/-- Actual independent drift F is centered in the second mark. -/
theorem mid_drift_center_exact {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) {r h s : ℝ} (hr : 0<r) (hh : 0<h)
    (hs : s∈profileTimeInterval T) (i : Phase) :
    (∫ j,micTriDrift T h (shellSymmetrisedKernel α χ r f) Φ s i j ∂(vlasovMeasure f s))=0 := by
  obtain ⟨C,hC,HC⟩ := msh_shell_bounded hα hbase hχ hr
  exact mid_drift_center_of_kernel hbase hframe _ (msh_shell_continuousOn hα hbase hχ hr) hC HC
    (fun t ht=> (msh_shell_separatelyCentred hα hbase hχ hr ht).1) hh hs i

end RieszChaos.ProofsB
