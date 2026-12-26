module
public import RieszChaos.ProofsB.Mid.MidPhysicalData
public import RieszChaos.ProofsB.Mid.MidRawZIntegrable
public import RieszChaos.ProofsB.Mid.MidRetainedTIntegrable
public import RieszChaos.ProofsB.IndBDischarge
public import RieszChaos.ProofsB.MshSSC
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
/-- Actual raw legitimacy at an admissible physical scale; only
integrability of the exact shifted residual E₂ remains explicit.
The independent residual E₁ uses the existing M4/IndB lemma. -/
theorem mid_physical_fixed_actual {N : ℕ} {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {sc : MidScales} (hsc : MidPhysicalScales sc N)
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S)
    (hE₂ : ∀ s∈Icc (0:ℝ) T,Integrable (fun X=>
      particleTransportDerivative T S (midPhysicalZ α T f Φ χ sc) s X-midPhysicalW α T f Φ χ sc s X) (productLaw f s N)) :
    MidPhysicalFixed α T f χ sc S (midPhysicalP α T f Φ χ sc) (midPhysicalZ α T f Φ χ sc) (midPhysicalW α T f Φ χ sc) := by
  obtain ⟨hr,hh,hh1,hc,hcB,hν,hL,hL1⟩ := hsc
  have hP := msh_pairAvg_ssc (N:=N) hα hb hframe hh χ hχ _ hr hS
  obtain ⟨hZm,hZt⟩ := mid_raw_correction_actual_reg hα hb hframe hχ hc hcB hν hL hr hh hS
  have hPint (s : ℝ) (hs : s∈Icc 0 T) := indb_microIntegrable_mshPClamp (N:=N) hα hb hframe hS hχ hr hh
    (show s∈profileTimeInterval T from ⟨hs.1,by linarith [hs.2]⟩)
  have hZint (s : ℝ) (hs : s∈Icc 0 T) := mid_raw_Z_integrable (N:=N) hα hb hframe hχ hc hcB hν hL hr hh hs
  have hWint (s : ℝ) (hs : s∈Icc 0 T) := mid_retained_T_integrable (N:=N) hα hb hframe hχ hc hcB hν hr hh hh1 hs
  refine ⟨hP.symmetric,?_,hP.measurable,hZm,hP.transport,hZt,?_,?_,?_,?_,?_,?_,hE₂⟩
  · intro t τ X
    exact mid_raw_correction_symmetric _ _ t τ X
  · intro s hs
    exact (hPint s hs).1
  · intro s hs
    exact (hZint s hs).1
  · intro s hs
    exact (hZint s hs).2
  · intro s hs
    exact (hWint s hs).1.aestronglyMeasurable
  · intro s hs
    exact (hWint s hs).2.2
  · intro s hs
    exact (hPint s hs).2.add (hWint s hs).2.1
end RieszChaos.ProofsB
