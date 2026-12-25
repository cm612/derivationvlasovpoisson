module
public import ChaosF.Section4.Proofs.FrameOmitSumCore
public import ChaosF.Section4.Proofs.FrameOmitPartition
public import ChaosF.Section4.Proofs.FrameOmitScales

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical MeasureTheory

/-- The clipped intervals cover exactly the observed prefix. -/
theorem frame_omit_full_partition {l te : ℝ} (hl : 0<l) (ht : 0≤te) (f : ℝ→ℝ)
    (hf : IntervalIntegrable f volume 0 te) :
    ∑ j∈range (nSteps l te),∫ u in (startOf l j)..(endOf l te j),f u=∫ u in (0:ℝ)..te,f u := by
  let P := fun t=>∫ u in (0:ℝ)..t,f u
  obtain ⟨h0,hend,hmid,hmem⟩ := frame_near_endpoints hl ht
  have he (j : ℕ) (hj : j∈range (nSteps l te)) :
      (∫ u in (startOf l j)..(endOf l te j),f u)=P (frameNearEnd l te (j+1))-P (frameNearEnd l te j) := by
    have hm := hmid j (mem_range.mp hj)
    have h := frame_fine_interval l te hl ht j (mem_range.mp hj)
    rw [hm.1,hm.2]
    exact frame_omit_primitive ht
      (by simpa [startOf] using h.1)
      (by simpa [startOf,endOf,Nat.cast_add,Nat.cast_one] using h.2.1)
      (by simpa [endOf,Nat.cast_add,Nat.cast_one] using h.2.2.1) hf
  rw [sum_congr rfl he]
  have htel : (∑ j∈range (nSteps l te),(P (frameNearEnd l te (j+1))-P (frameNearEnd l te j)))=
      P (frameNearEnd l te (nSteps l te))-P (frameNearEnd l te 0) :=
    Finset.sum_range_sub (fun j=>P (frameNearEnd l te j)) (nSteps l te)
  rw [htel,h0,hend]
  simp [P]

theorem frame_omit_nominal_count {l h T te : ℝ} (hh : 0<h) (hh₁ : h≤1)
    (hl : l∈Icc (h/2) h) (hte : te∈Icc 0 T) :
    (nSteps l te:ℝ)*h≤2*(T+1) := by
  have hp : 0<l := (half_pos hh).trans_le hl.1
  have hceil := Nat.ceil_lt_add_one (div_nonneg hte.1 hp.le)
  have hmul := (lt_div_iff₀ hp).mp (show (nSteps l te:ℝ)<(te+l)/l by
    rw [add_div,div_self hp.ne']; exact hceil)
  have h := mul_le_mul_of_nonneg_left hl.1 (show 0≤(nSteps l te:ℝ) by positivity)
  nlinarith only [hmul,h,hte.2,hl.2,hh₁]

end ChaosF.Proofs
