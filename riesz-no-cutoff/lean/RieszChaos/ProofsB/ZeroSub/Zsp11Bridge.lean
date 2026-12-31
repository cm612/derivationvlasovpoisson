module

public import RieszChaos.ProofsB.ZeroSub.ZspDefs
public import RieszChaos.ProofsB.ZeroSub.Zsp11Dens

/-! # zsp_11 bridge: the uniform analytic input `Zsp11Setting` from `ZsbFamily` and `ZspBasic` -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace RieszChaos.ProofsB

theorem zsp11_setting {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}
    {D : LinearisedData α T f} (H : ZsbFamily α T f F (rieszField α f)) (hb : ZspBasic D F) :
    Zsp11Setting α F (processTimeInterval T) where
  pos := fun N hN s hs z =>
    (H.trans N hN).positive s (mem_profileTimeInterval_of_mem_processTimeInterval hs) z
  smooth := fun N hN s hs =>
    (H.smooth N s (mem_profileTimeInterval_of_mem_processTimeInterval hs)).of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  prob := fun N hN s hs =>
    zer_oneParticle_isProb _ (H.prob N s (mem_profileTimeInterval_of_mem_processTimeInterval hs))
  score := by
    obtain ⟨C, hC, hS⟩ := H.score (1 / 512 : ℝ) (by norm_num) (by norm_num)
    exact ⟨C, hC, fun N hN s hs z =>
      (hS N hN s (mem_profileTimeInterval_of_mem_processTimeInterval hs)).1 z⟩
  score_meas := fun N hN s hs =>
    H.score_meas N hN s (mem_profileTimeInterval_of_mem_processTimeInterval hs)
  decay := by
    obtain ⟨A, hA, hD⟩ := H.decay 4
    exact ⟨A, hA, fun N hN s hs z => hD N hN s (mem_profileTimeInterval_of_mem_processTimeInterval hs) z⟩
  field := by
    obtain ⟨C, hC, hE⟩ := H.field
    exact ⟨C, hC, fun N hN s hs x =>
      (hE N hN s (mem_profileTimeInterval_of_mem_processTimeInterval hs) x).1⟩
  field_meas := fun N hN s hs =>
    H.field_meas N hN s (mem_profileTimeInterval_of_mem_processTimeInterval hs)
  weight := fun q hq0 hq1 => by
    obtain ⟨c, hc, hw⟩ := hb.weight q hq0 hq1
    exact ⟨c, hc, fun N hN s hs => hw N hN s (mem_profileTimeInterval_of_mem_processTimeInterval hs)⟩

end RieszChaos.ProofsB
