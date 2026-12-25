module
public import RieszChaos.ProofsB.Mid.MidCenteredAnnulusReg
public import RieszChaos.ProofsB.Mid.MidVectorTriReg
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Set MeasureTheory
open scoped Interval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
/-- The genuine globally clamped impulse is jointly C¹ on the full
transport interval. All time and phase regularity inputs discharged
by the fixed-law averaged annulus. -/
theorem mid_A_clamped_joint_reg {α T c B ν L : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) (hc : 0<c) (hcB : c≤B) (hν : 0<ν) (hL : 0<L) :
    ContDiffOn ℝ 1 (fun q : ℝ×Phase×Phase=>midAClamped α T χ c B ν L f Φ q.1 q.2.1 q.2.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase×Phase))) := by
  obtain ⟨hβc,hβd,hβgc⟩ := mid_centered_annulus_reg hα.1 hb hframe hχ hc hcB hν
  have H := mid_vector_tri_reg hα hb hframe hL (midAnnulusClamped α T χ c B ν f) hβc hβd hβgc
  apply H.congr
  intro q hq
  unfold midAClamped
  rw [micClamp_of_mem hq.1]
end RieszChaos.ProofsB
