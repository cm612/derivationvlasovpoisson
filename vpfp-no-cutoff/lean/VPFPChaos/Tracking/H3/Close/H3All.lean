module

public import VPFPChaos.Tracking.H3.Close.H3ExtNorm
public import VPFPChaos.Tracking.H3.Close.FluxRepMain
public import VPFPChaos.Tracking.H3.Close.MomentInput
public import VPFPChaos.Tracking.H3.Close.FiniteMain

/-!
# Final H3 assembly

Combines the four residual inputs (`MomentInput`, `FiniteInput`, the corrected
tilted `ExtNormInput`, and `FluxRepInput`) into the frozen target
`Interface.trkH3All`, with no residual hypotheses.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3Close

/-- **Block H3** with no residual hypotheses. -/
theorem trkH3All_proved : VPFPChaos.Tracking.Interface.trkH3All := by
  have hMom : trkH3Close_MomentInput := trkH3Close_MomentInput_proved
  have hFin : trkH3Close_FiniteInput := trkH3Fin_finiteInput
  have hExt : trkH3Close_ExtNormInput := trkH3Close_extNormInput_of_finite hFin
  have hFlux : trkH3Close_FluxRepInput := trkH3Close_FluxRepInput_proved
  exact trkH3Close_all_of_residuals ⟨hMom, hFin, hFlux, hExt⟩

end VPFPChaos.Tracking.H3Close
