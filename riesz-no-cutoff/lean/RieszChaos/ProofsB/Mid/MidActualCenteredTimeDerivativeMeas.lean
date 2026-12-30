module

public import RieszChaos.ProofsB.Mid.MidCenteredTimeMeas
public import RieszChaos.ProofsB.Mid.MidActualCenteredDerivative

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 500000

/-- Actual centered fderiv is jointly measurable on clamped time
and both phase marks. The clamped clock remains in the interval
where the differentiation-under-centering identity holds. -/
theorem mid_actual_centered_time_derivative_measurable {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : 1<α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) {s L c B ν : ℝ}
    (hs : s∈Icc 0 T) (hL : 0≤L) (hL1 : L≤1) (hc : 0<c) (hcB : c≤B) (hν : 0<ν) :
    Measurable (fun q : ℝ×Phase×Phase=>fderiv ℝ
      (fun v : Pos=>centredKernel α f χ B c ν Φ (s+clamp01 L q.1) s (q.2.1.1,v) q.2.2) q.2.1.2) := by
  have hm := mid_centered_raw_derivative_time_measurable hα hbase hframe hχ hs hL hL1 hc hcB hν
  have he (q : ℝ×Phase×Phase) :
      fderiv ℝ (fun v : Pos=>centredKernel α f χ B c ν Φ (s+clamp01 L q.1) s (q.2.1.1,v) q.2.2) q.2.1.2 =
      (fderiv ℝ (fun v : Pos=>rawKernel α χ B c ν Φ (s+clamp01 L q.1) s (q.2.1.1,v) q.2.2) q.2.1.2)-
        ∫ y,fderiv ℝ (fun v : Pos=>rawKernel α χ B c ν Φ (s+clamp01 L q.1) s (q.2.1.1,v) y) q.2.1.2 ∂(vlasovMeasure f s) :=
    (mid_actual_centered_derivative hα hbase hframe hχ hs (clamp01_mem hL q.1).1
      ((clamp01_mem hL q.1).2.trans hL1) hc hcB hν q.2.1.1 q.2.1.2 q.2.2).fderiv
  simp_rw [he]
  exact hm

end RieszChaos.ProofsB
