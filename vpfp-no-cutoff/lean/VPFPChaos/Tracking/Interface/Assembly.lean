module

public import VPFPChaos.Tracking.Statements
public import VPFPChaos.Tracking.Interface.L
public import VPFPChaos.Tracking.Interface.S1
public import VPFPChaos.Tracking.Interface.S2
public import VPFPChaos.Tracking.Interface.S3
public import VPFPChaos.Tracking.Interface.A1
public import VPFPChaos.Tracking.Interface.A2
public import VPFPChaos.Tracking.Interface.A3
public import VPFPChaos.Tracking.Interface.A4
public import VPFPChaos.Tracking.Interface.H1
public import VPFPChaos.Tracking.Interface.H2
public import VPFPChaos.Tracking.Interface.H3
public import VPFPChaos.Tracking.Interface.H4
public import VPFPChaos.Tracking.Interface.F1
public import VPFPChaos.Tracking.Interface.F2
public import VPFPChaos.Tracking.Interface.F3
public import VPFPChaos.Tracking.Interface.V1
public import VPFPChaos.Tracking.Interface.V2
public import VPFPChaos.Tracking.Interface.V3
public import VPFPChaos.Tracking.Interface.V4
public import VPFPChaos.Tracking.Interface.R1
public import VPFPChaos.Tracking.Interface.R2
public import VPFPChaos.Tracking.Interface.R3
public import VPFPChaos.Tracking.Interface.X1
public import VPFPChaos.Tracking.Interface.X2
public import VPFPChaos.Tracking.Interface.X3

/-!
# Assembly of the tracking interfaces

This module conjoins the 25 block interfaces of `VPFPChaos.Tracking.Interface` and proves
that, together, they imply the frozen `VPFPChaos.Tracking.AllClaims`. Only the five
terminal bundles are used for the conclusion: `S1` (existence), `V4` (total variation),
`X1` (path coupling), `X3` (tracking upper bound and `W_p`), and `L` (tracking lower bound
and the infinite moment). Every nonterminal interface is still kept in the conjunction, so
the assembly certifies the full interface set.

Main declarations: `trkAllInterfaces`, `trkAllInterfaces_implies_allClaims`, `trkAssembly`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Interface

open VPFPChaos.Tracking

/-- The conjunction of all 25 block interface propositions of `VPFP-tracking.tex`,
in plan order: `L, S1-S3, A1-A4, H1-H4, F1-F3, V1-V4, R1-R3, X1-X3`. -/
def trkAllInterfaces : Prop :=
  trkLAll ∧ trkS1All ∧ trkS2All ∧ trkS3All ∧
  trkA1All ∧ trkA2All ∧ trkA3All ∧ trkA4All ∧
  trkH1All ∧ trkH2All ∧ trkH3All ∧ trkH4All ∧
  trkF1All ∧ trkF2All ∧ trkF3All ∧
  trkV1All ∧ trkV2All ∧ trkV3All ∧ trkV4All ∧
  trkR1All ∧ trkR2All ∧ trkR3All ∧
  trkX1All ∧ trkX2All ∧ trkX3All

/-- All 25 block interfaces together imply the frozen `AllClaims`: the six headline
claims are the first conjuncts of the terminal bundles `S1`, `V4`, `X1`, `X3` and `L`. -/
theorem trkAllInterfaces_implies_allClaims (h : trkAllInterfaces) :
    VPFPChaos.Tracking.AllClaims := by
  obtain ⟨hL, hS1, _hS2, _hS3, _hA1, _hA2, _hA3, _hA4,
    _hH1, _hH2, _hH3, _hH4, _hF1, _hF2, _hF3,
    _hV1, _hV2, _hV3, hV4, _hR1, _hR2, _hR3, hX1, _hX2, hX3⟩ := h
  -- `trkS1All` = `ExistenceClaim ∧ ...`, `trkV4All` = `TVClaim ∧ ...`,
  -- `trkX1All` = `PathClaim ∧ ...`, `trkX3All` = `TrackUpperClaim ∧ WpClaim ∧ ...`,
  -- and `trkLAll` is literally `TrackLowerClaim` with no extra conjunct.
  exact ⟨hS1.1, hV4.1, hX1.1, hX3.1, hL, hX3.2.1⟩

/-- The same implication stated with all 25 interface propositions as separate hypotheses. -/
theorem trkAssembly
    (hL : trkLAll) (hS1 : trkS1All) (hS2 : trkS2All) (hS3 : trkS3All)
    (hA1 : trkA1All) (hA2 : trkA2All) (hA3 : trkA3All) (hA4 : trkA4All)
    (hH1 : trkH1All) (hH2 : trkH2All) (hH3 : trkH3All) (hH4 : trkH4All)
    (hF1 : trkF1All) (hF2 : trkF2All) (hF3 : trkF3All)
    (hV1 : trkV1All) (hV2 : trkV2All) (hV3 : trkV3All) (hV4 : trkV4All)
    (hR1 : trkR1All) (hR2 : trkR2All) (hR3 : trkR3All)
    (hX1 : trkX1All) (hX2 : trkX2All) (hX3 : trkX3All) :
    VPFPChaos.Tracking.AllClaims :=
  trkAllInterfaces_implies_allClaims
    ⟨hL, hS1, hS2, hS3, hA1, hA2, hA3, hA4,
      hH1, hH2, hH3, hH4, hF1, hF2, hF3,
      hV1, hV2, hV3, hV4, hR1, hR2, hR3, hX1, hX2, hX3⟩

end VPFPChaos.Tracking.Interface
