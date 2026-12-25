module
public import ChaosF.Section4.Proofs.FrameOmitScaleCore
public import ChaosF.Section9.LongDefs

@[expose] public section
namespace ChaosF.Proofs
open ChaosF.S9

theorem frame_omit_pplus_le (N : ℕ) (hN : 2 ≤ N) :
    0 ≤ pPlus (scH N) N ∧ pPlus (scH N) N ≤ 3 * (N : ℝ) ^ (119251 * eta) := frame_omit_pplus_num_le N hN

theorem frame_omit_scales (N : ℕ) (hN : 2≤N) :
    dm N≤scd N ∧ dm N≤scTau N ∧ scd N≤2*scTau N ∧
    (N:ℝ)^(-10:ℝ)≤scH N ∧
    pPlus (scH N) N*scTau N≤3*likelihoodScale N*powScale (-80000) N ∧
    pPlus (scH N) N*(scTau N+likelihoodScale N*charge N/dm N^2)≤
      6*likelihoodScale N*powScale (-80000) N := frame_omit_scales_num N hN

end ChaosF.Proofs
