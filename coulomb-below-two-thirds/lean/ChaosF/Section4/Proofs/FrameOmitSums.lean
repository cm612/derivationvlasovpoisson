module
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
  rw [sum_congr rfl he,sum_range_sub,h0,hend]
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

/-- The signed inner-block term is retained once. Each step has a
nonnegative projection/far/close error bound, and the absolute
non-J work is bounded by the same nonnegative error terms. -/
theorem frame_omit_sum_assembly (n : ℕ) (full kept inner proj far mix reg ab : ℕ→ℝ)
    (Cp Cs : ℝ) (hCp : 0≤Cp) (hCs : 1≤Cs)
    (hproj : ∀ j<n,0≤proj j) (hfar : ∀ j<n,0≤far j)
    (hmix : ∀ j<n,0≤mix j) (hreg : ∀ j<n,0≤reg j)
    (hstep : ∀ j<n,|full j-kept j-inner j|≤Cp*proj j+Cs*(far j+mix j+reg j))
    (habs : ∀ j<n,ab j≤far j+mix j+reg j) :
    |(∑ j∈range n,full j)-∑ j∈range n,kept j|≤
      |∑ j∈range n,inner j|+Cp*(∑ j∈range n,proj j)+
        Cs*((∑ j∈range n,far j)+(∑ j∈range n,mix j)+(∑ j∈range n,reg j)) ∧
    (∑ j∈range n,ab j)≤
      |∑ j∈range n,inner j|+Cp*(∑ j∈range n,proj j)+
        Cs*((∑ j∈range n,far j)+(∑ j∈range n,mix j)+(∑ j∈range n,reg j)) := by
  have hsum : |∑ j∈range n,(full j-kept j-inner j)|≤
      Cp*(∑ j∈range n,proj j)+Cs*((∑ j∈range n,far j)+(∑ j∈range n,mix j)+(∑ j∈range n,reg j)) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ j∈range n,(Cp*proj j+Cs*(far j+mix j+reg j)) := sum_le_sum fun j hj=>hstep j (mem_range.mp hj)
      _ = _ := by simp_rw [sum_add_distrib,←mul_sum]
  have hsum' : |(∑ j∈range n,full j)-(∑ j∈range n,kept j)-(∑ j∈range n,inner j)|≤_ := by
    simpa only [sum_sub_distrib] using hsum
  refine ⟨?_,?_⟩
  · have h := abs_add_le ((∑ j∈range n,full j)-(∑ j∈range n,kept j)-(∑ j∈range n,inner j)) (∑ j∈range n,inner j)
    rw [sub_add_cancel] at h
    linarith only [h,hsum']
  · have h := sum_le_sum (s:=range n) fun j hj=>habs j (mem_range.mp hj)
    simp only [sum_add_distrib] at h
    have hnon : 0≤(∑ j∈range n,far j)+(∑ j∈range n,mix j)+(∑ j∈range n,reg j) := by
      exact add_nonneg (add_nonneg (sum_nonneg fun j hj=>hfar j (mem_range.mp hj))
        (sum_nonneg fun j hj=>hmix j (mem_range.mp hj))) (sum_nonneg fun j hj=>hreg j (mem_range.mp hj))
    have hP := mul_nonneg hCp (sum_nonneg fun j hj=>hproj j (mem_range.mp hj))
    linarith [mul_le_mul_of_nonneg_right hCs hnon,abs_nonneg (∑ j∈range n,inner j)]

end ChaosF.Proofs
