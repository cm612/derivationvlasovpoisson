module
public import ChaosF.Section4.Proofs.FrameOmitSumCore
public import ChaosF.Section4.Proofs.FrameOmitPartition
public import ChaosF.Section4.Proofs.FrameOmitScales

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical MeasureTheory

theorem frame_omit_full_partition {l te : ℝ} (hl : 0 < l) (ht : 0≤te) (f : ℝ→ℝ)
    (hf : IntervalIntegrable f volume 0 te) :
    ∑ j∈range (nSteps l te),∫ u in (startOf l j)..(endOf l te j),f u=∫ u in (0:ℝ)..te,f u := frame_omit_full_partition_num hl ht f hf

theorem frame_omit_nominal_count {l h T te : ℝ} (hh : 0 < h) (hh₁ : h≤1)
    (hl : l∈Icc (h/2) h) (hte : te∈Icc 0 T) :
    (nSteps l te:ℝ)*h≤2*(T+1) := frame_omit_nominal_count_num hh hh₁ hl hte

end ChaosF.Proofs
