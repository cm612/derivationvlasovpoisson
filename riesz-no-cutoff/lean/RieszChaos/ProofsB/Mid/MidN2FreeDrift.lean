module

public import RieszChaos.ProofsB.Mid.MidCenteredTransport
public import RieszChaos.ProofsB.Mid.MidVectorTriangularDrift

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set Filter
open scoped Interval
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 550000

/-- Exact D₀A=U−R along the actual independent characteristics,
including the centered kernel and endpoints of the physical time
interval. The clamped extension is used only to differentiate the
continuous scalar time signal, and coincides with the true impulse
on [0,T]. -/
theorem mid_N2_free_drift {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : 1<α) (hT : 0<T) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) {c B ν L s : ℝ} (hc : 0<c) (hcB : c≤B) (hν : 0<ν)
    (hL : 0<L) (hL1 : L≤1) (hs : s∈Icc 0 T) (p z : Phase) :
    HasDerivWithinAt (fun r=>n2A α f χ B c ν L r Φ (Φ r s p) (Φ r s z))
      (L⁻¹ • n2LU α f χ B c ν L s Φ p z-centredKernel α f χ B c ν Φ s s p z)
      (Icc 0 T) s := by
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  let g (t : ℝ) := centredKernel α f χ B c ν Φ (micClamp T t) s p z
  have hg : Continuous g := mid_centered_signal_continuous hα hT hbase hframe hχ hc hcB hν hs' p z
  have hrep (r : ℝ) (hr : r∈Icc 0 T) :
      n2A α f χ B c ν L r Φ (Φ r s p) (Φ r s z)=∫ u in (0:ℝ)..L,(1-u/L)•g (r+u) := by
    unfold n2A
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hL.le] at hu
    have hr' : r∈profileTimeInterval T := ⟨hr.1,by linarith [hr.2]⟩
    have hru : r+u∈profileTimeInterval T := ⟨by linarith [hr.1,hu.1],by linarith [hr.2,hu.2]⟩
    change (1-u/L)•centredKernel α f χ B c ν Φ (r+u) r (Φ r s p) (Φ r s z) = (1-u/L)•centredKernel α f χ B c ν Φ (micClamp T (r+u)) s p z
    rw [micClamp_of_mem hru,mid_centered_transport hα hbase hframe hχ hc hcB hν hs' hr' hru p z]
  have hU : (∫ u in (0:ℝ)..L,g (s+u))=n2LU α f χ B c ν L s Φ p z := by
    unfold n2LU
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hL.le] at hu
    have hsu : s+u∈profileTimeInterval T := ⟨by linarith [hs.1,hu.1],by linarith [hs.2,hu.2]⟩
    change centredKernel α f χ B c ν Φ (micClamp T (s+u)) s p z=centredKernel α f χ B c ν Φ (s+u) s p z
    rw [micClamp_of_mem hsu]
  have hg0 : g s=centredKernel α f χ B c ν Φ s s p z := by unfold g; rw [micClamp_of_mem hs']
  have H := mid_vector_tri_drift g hg hL s
  rw [hU,hg0] at H
  exact H.hasDerivWithinAt.congr_of_eventuallyEq
    (eventually_nhdsWithin_of_forall (fun r hr=>hrep r hr)) (hrep s hs)

end RieszChaos.ProofsB
