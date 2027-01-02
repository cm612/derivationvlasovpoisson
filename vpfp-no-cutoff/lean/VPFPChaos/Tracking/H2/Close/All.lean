module

public import VPFPChaos.Tracking.H2.Close.AsmC3
public import VPFPChaos.Tracking.H2.Close.AsmTime
public import VPFPChaos.Tracking.H2.Close.AsmHk
public import VPFPChaos.Tracking.H2.Close.AsmRate2
public import VPFPChaos.Tracking.H2.Close.AsmTransfer
public import VPFPChaos.Tracking.H2.Close.DynTimeSurv
public import VPFPChaos.Tracking.H2.Identity

/-!
# Assembly of `trkH2All` (Asm6)

Final assembly of the H2 weak forward inequality from the support lemmas `trkH2a_*`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2.Close

open CoulombCutoff MeasureTheory Set Filter Classical
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- The H2 weak forward inequality `trkH2All`. -/
theorem trkH2_all : VPFPChaos.Tracking.Interface.trkH2All := by
  intro T C0 m κ hT hm hκ φ hφ b M0 hb hM0 L0 hL0 N ν hN hIn fIn W E γ C₀' hC₀ hRef
    n hn1 hn2 Z hZ t ht u Gfun mfun hB k hk α hα ψ hψ hψc hψ0 s r hs hsr hrt htT
  rcases eq_or_lt_of_le hsr with rfl | hlt
  · simp
  · sorry

end VPFPChaos.Tracking.H2.Close
