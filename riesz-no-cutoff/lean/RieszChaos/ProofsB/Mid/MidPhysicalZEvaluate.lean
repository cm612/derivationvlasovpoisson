module
public import RieszChaos.ProofsB.Mid.MidPhysicalData
public import RieszChaos.ProofsB.Mid.MidUniformZActual
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
/-- At actual times the global clamp does not change the triangular
primitive or the annular impulse. -/
theorem mid_physical_Z_evaluate {N : ℕ} {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {sc : MidScales} (hsc : MidPhysicalScales sc N)
    {s : ℝ} (hs : s∈Icc (0:ℝ) T) (X : Config N) :
    midPhysicalZ α T f Φ χ sc s X =
      (N:ℝ)⁻¹*midTripleSum (fun i j k=>
        shlP T (sc.h N) α χ (sc.r N) f Φ s ((X i).1,(X i).2+(N:ℝ)⁻¹•n2A α f χ (sc.B N) (sc.c N) (sc.nu N) (sc.L N) s Φ (X i) (X k)) (X j)-
        shlP T (sc.h N) α χ (sc.r N) f Φ s (X i) (X j)) := by
  obtain ⟨hr,hh,hh1,hc,hcB,hν,hL,hL1⟩ := hsc
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  unfold midPhysicalZ midRawCorrection
  simp_rw [micClamp_of_mem hs',mid_A_clamped_eq_N2 hα.1 hb hframe hχ hc hcB hν hL hL1 hs]
end RieszChaos.ProofsB
