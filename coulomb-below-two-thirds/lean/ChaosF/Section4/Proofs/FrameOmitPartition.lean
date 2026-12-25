module
public import ChaosF.Section4.Proofs.FrameOmitPartitionCore
public import ChaosF.Section4.FrameDefs

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical MeasureTheory
open scoped Interval

theorem frame_omit_block_integral (l H te : ℝ) (k : ℕ) (hl : 0 < l) (hk : 0 < k)
    (hH : H=(k:ℝ)*l) (hte : 0≤te) (f : ℕ→ℝ→ℝ)
    (hint : ∀ g,IntervalIntegrable (f g) volume 0 te) :
    ∑ j∈range (nSteps l te),∫ u in (startOf l j)..(endOf l te j),f (j/k) u =
    ∑ g∈range (nSteps H te),∫ u in (startOf H g)..(endOf H te g),f g u := frame_omit_block_integral_num l H te k hl hk hH hte f hint

theorem frame_omit_inner_J {N : ℕ} (R : Run N) (E : Env) (Z : ℝ→Config N) (te : ℝ) (j : ℕ)
    (hni : 0 < nInner E.T N) (hno : 0 < nOuter E.T N) (hl : 0 < innerLen E.T N)
    (hpart₁ : blockLen E.T N=(nOuter E.T N:ℝ)*outerLen E.T N)
    (hpart₂ : outerLen E.T N=(nInner E.T N:ℝ)*innerLen E.T N) :
    (R.inner E Z te j).J=R.U E Z te (j/(nOuter E.T N*nInner E.T N)) := by
  have hk := Nat.mul_pos hno hni
  have hpart : blockLen E.T N=((nOuter E.T N*nInner E.T N:ℕ):ℝ)*innerLen E.T N := by
    rw [hpart₁,hpart₂,Nat.cast_mul]; ring
  change R.U E Z te ⌊startOf (innerLen E.T N) j/blockLen E.T N⌋₊=_
  rw [show startOf (innerLen E.T N) j=(j:ℝ)*innerLen E.T N from rfl,
    frame_omit_block_floor j _ _ _ hl hk hpart]

end ChaosF.Proofs
