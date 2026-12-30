module

public import RieszChaos.ProofsB.Mid.MidCenteredSignal
public import RieszChaos.ProofsB.Mid.MidActualAClamped
public import RieszChaos.ProofsB.Mid.MidVectorTriangularDrift

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set Filter
open scoped Interval
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000

/-- The globally clamped physical A has an exact free-flow derivative
throughout the entire profile interval, including when its future
window reaches T+1. This avoids trying to extend the unprovided
characteristics beyond their certified time domain. -/
theorem mid_A_clamped_free_drift {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : 1<α) (hT : 0<T) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) {c B ν L s : ℝ} (hc : 0<c) (hcB : c≤B) (hν : 0<ν)
    (hL : 0<L) (hs : s∈profileTimeInterval T) (p z : Phase) :
    HasDerivWithinAt (fun r=>midAClamped α T χ c B ν L f Φ r (Φ r s p) (Φ r s z))
      (L⁻¹ • (∫ u in (0:ℝ)..L,centredKernel α f χ B c ν Φ (micClamp T (s+u)) s p z)
        -centredKernel α f χ B c ν Φ s s p z) (profileTimeInterval T) s := by
  let g (t : ℝ) := centredKernel α f χ B c ν Φ (micClamp T t) s p z
  have hg : Continuous g := mid_centered_signal_continuous hα hT hbase hframe hχ hc hcB hν hs p z
  have hrep (r : ℝ) (hr : r∈profileTimeInterval T) :
      midAClamped α T χ c B ν L f Φ r (Φ r s p) (Φ r s z)=∫ u in (0:ℝ)..L,(1-u/L)•g (r+u) := by
    unfold midAClamped
    rw [micClamp_of_mem hr]
    apply intervalIntegral.integral_congr
    intro u hu
    let t := micClamp T (r+u)
    have ht : t∈profileTimeInterval T := micClamp_mem hT _
    change (1-u/L)•midAnnulusClamped α T χ c B ν f t (Φ t r (Φ r s p)) (Φ t r (Φ r s z)) =
      (1-u/L)•centredKernel α f χ B c ν Φ t s p z
    rw [hframe.characteristics.composition t ht r hr s hs p,hframe.characteristics.composition t ht r hr s hs z]
    unfold midAnnulusClamped centredKernel
    rw [micClamp_of_mem ht,mid_N2_raw_eq,mid_N2_mean_eq hα hbase hframe ht hs hχ hc hcB hν]
  have hg0 : g s=centredKernel α f χ B c ν Φ s s p z := by unfold g; rw [micClamp_of_mem hs]
  have H := mid_vector_tri_drift g hg hL s
  rw [hg0] at H
  exact H.hasDerivWithinAt.congr_of_eventuallyEq
    (eventually_nhdsWithin_of_forall (fun r hr=>hrep r hr)) (hrep s hs)

end RieszChaos.ProofsB
