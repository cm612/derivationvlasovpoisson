module

public import RieszChaos.ProofsB.SoftReverse.SdpgScore
public import RieszChaos.ProofsB.SoftReverse.SdprMain
public import RieszChaos.ProofsB.SoftReverse.Sdvc3Input
public import RieszChaos.ProofsB.SoftUniform.T5bFlowCompareClassical

/-! # S3 of `sdpg_comparison` (prefix `sdpg_`): the profile comparison `SdvProfileComparison`

The flow hypothesis `hflow` of `sdpr_hR` comes from `sun_flow_dist_classical` (the regularised
characteristics against the frozen classical frame `Φ0`), the score hypothesis `hscore` from S2. -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.ProofsB.SoftUniform

/-- **Main theorem of the profile comparison.** -/
theorem sdpg_comparison : SdvProfileComparison := by
  intro σ T0 χ B f fd h Φ0 hΦ0 Φ hΦ T hT hTT0 C hD
  obtain ⟨Cfl, hCfl0, hfl⟩ := sun_flow_dist_classical σ T0 χ B h.hσ0 h.hT0 h.cutoff
  obtain ⟨Ks, hKs⟩ := sdpg_score h Φ hΦ
  have hflow : ∃ K : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ s ∈ softTimeInterval T, ∀ z : Phase,
      dist (Φ N s 0 z) (Φ0 s 0 z) ≤ K * softCutoffScale σ N :=
    ⟨Cfl, fun N hN s hs z => hfl h Φ Φ0 hΦ hΦ0 N hN s ⟨hs.1, hs.2.trans hTT0⟩ z⟩
  have hscore : ∃ K : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ s ∈ softTimeInterval T, ∀ z : Phase,
      ‖velocityScore (fd N) s z - velocityScore f s z‖ ≤ K * Real.sqrt (softCutoffScale σ N) :=
    ⟨Ks, fun N hN s hs z => hKs N hN s ⟨hs.1, hs.2.trans hTT0⟩ z⟩
  obtain ⟨C₁, hC₁⟩ := sdpr_hR h hΦ0 Φ hT hTT0 C hD hflow hscore
  exact ⟨C₁, 1, fun N hN s hs z z' => hC₁ N hN s hs z z'⟩

end RieszChaos.ProofsB
