module

public import RieszChaos.ProofsB.Mid.MidCenteredSignal

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Set
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 400000

/-- Exact free transport reindexing of the *centered* annulus.
Both centerings are the same physical-time convolution, proved
by transport of the starting law in MidN2Adapter. -/
theorem mid_centered_transport {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : 1<α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) {c B ν s r t : ℝ} (hc : 0<c) (hcB : c≤B) (hν : 0<ν)
    (hs : s∈profileTimeInterval T) (hr : r∈profileTimeInterval T) (ht : t∈profileTimeInterval T)
    (p z : Phase) :
    centredKernel α f χ B c ν Φ t r (Φ r s p) (Φ r s z)=centredKernel α f χ B c ν Φ t s p z := by
  have h1 := hframe.characteristics.composition t ht r hr s hs p
  have h2 := hframe.characteristics.composition t ht r hr s hs z
  unfold centredKernel
  rw [mid_N2_raw_eq,mid_N2_raw_eq,
    mid_N2_mean_eq hα hbase hframe ht hr hχ hc hcB hν,
    mid_N2_mean_eq hα hbase hframe ht hs hχ hc hcB hν,h1,h2]

end RieszChaos.ProofsB
