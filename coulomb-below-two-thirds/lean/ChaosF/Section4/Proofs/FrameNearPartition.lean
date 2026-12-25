module
public import ChaosF.Section4.Proofs.PartitionLengths

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical
open scoped Interval

/-- Clipped partition endpoints. -/
noncomputable def frameNearEnd (l te : ℝ) (j : ℕ) : ℝ := min ((j:ℝ)*l) te

theorem frame_near_endpoints {l te : ℝ} (hl : 0<l) (ht : 0≤te) :
    frameNearEnd l te 0=0 ∧ frameNearEnd l te (nSteps l te)=te ∧
    (∀ j<nSteps l te, frameNearEnd l te j=startOf l j ∧
      frameNearEnd l te (j+1)=endOf l te j) ∧
    ∀ j,frameNearEnd l te j∈Icc 0 te := by
  refine ⟨?_,?_,?_,?_⟩
  · simp [frameNearEnd,ht]
  · have h := (div_le_iff₀ hl).mp (Nat.le_ceil (te/l))
    exact min_eq_right h
  · intro j hj
    have hlt : (j:ℝ)<te/l := by
      by_contra! hh
      have hc := Nat.ceil_le.mpr hh
      exact (not_le.mpr hj) hc
    refine ⟨min_eq_left ((lt_div_iff₀ hl).mp hlt).le,?_⟩
    simp [frameNearEnd,endOf]
  · intro j
    exact ⟨le_min (by positivity) ht,min_le_right _ _⟩

/-- The fine intervals and the primitive telescoping use the very same
clipped partition, including a possibly shortened last interval. -/
theorem frame_near_telescope {l te : ℝ} (hl : 0<l) (ht : 0≤te) (P : ℝ→ℝ) :
    (∑ j∈Finset.range (nSteps l te), (P (startOf l j)-P (endOf l te j)))=P 0-P te := by
  obtain ⟨h0,hend,hmid,_⟩ := frame_near_endpoints hl ht
  have he : ∀ j∈Finset.range (nSteps l te), P (startOf l j)-P (endOf l te j)=
      P (frameNearEnd l te j)-P (frameNearEnd l te (j+1)) := by
    intro j hj
    rw [(hmid j (Finset.mem_range.mp hj)).1,(hmid j (Finset.mem_range.mp hj)).2]
  rw [Finset.sum_congr rfl he,Finset.sum_range_sub',h0,hend]

/-- Number of inner steps and number of distinct averaging groups,
weighted by their *nominal* lengths, stay bounded independently of N. -/
theorem frame_near_partition_counts {T te : ℝ} {N : ℕ} (hN : 2≤N) (ht : te∈Icc 0 T)
    (hI : innerLen T N∈Icc (scH N/2) (scH N))
    (hA : avgLen T N∈Icc (scTau N/2) (scTau N))
    (hO : outerLen T N=(nInner T N:ℝ)*innerLen T N)
    (hni : 1≤nInner T N) (hna : 1≤nAvg T N) :
    let m := nSteps (innerLen T N) te
    let k := nAvg T N*nInner T N
    let g := m/k+1
    (m:ℝ)*scH N≤2*(T+1) ∧ (g:ℝ)*scTau N≤2*T+3 ∧
      ∀ j<m,j/k<g := by
  intro m k g
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hh : 0<scH N := Real.rpow_pos_of_pos hn0 _
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn0 _
  have hh1 : scH N≤1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num [eta])
  have hτ1 : scTau N≤1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num [eta])
  let l := innerLen T N
  have hl : 0<l := (half_pos hh).trans_le hI.1
  have hl1 : l≤1 := hI.2.trans hh1
  have hm : (m:ℝ)*l≤T+1 := by
    have h := Nat.ceil_lt_add_one (div_nonneg ht.1 hl.le : 0≤te/l)
    have h' := (lt_div_iff₀ hl).mp (show (m:ℝ)<(te+l)/l by
      rw [add_div,div_self hl.ne']; exact h)
    linarith [ht.2]
  have hmk : ((m/k:ℕ):ℝ)*(k:ℝ)≤m := by exact_mod_cast Nat.div_mul_le_self m k
  have hkl : (k:ℝ)*l=avgLen T N := by
    dsimp [k,l,avgLen]
    rw [hO]
    push_cast
    ring
  have hgA : ((m/k:ℕ):ℝ)*avgLen T N≤T+1 := by
    rw [←hkl,←mul_assoc]
    exact (mul_le_mul_of_nonneg_right hmk hl.le).trans hm
  refine ⟨?_,?_,fun j hj=>?_⟩
  · nlinarith only [hm,mul_le_mul_of_nonneg_left hI.1 (show 0≤(m:ℝ) by positivity)]
  · have h := mul_le_mul_of_nonneg_left hA.1 (show 0≤((m/k:ℕ):ℝ) by positivity)
    dsimp [g]
    push_cast
    nlinarith only [hgA,h,hτ1]
  · exact Nat.lt_succ_of_le (Nat.div_le_div_right hj.le)

theorem frame_near_group_sum {m k g : ℕ} (hmap : ∀ j<m,j/k<g)
    (F : ℕ→ℝ) {b : ℝ}
    (h : ∀ i, |∑ j∈(Finset.range m).filter (fun j=>j/k=i), F j|≤b) :
    |∑ j∈Finset.range m,F j|≤(g:ℝ)*b := by
  rw [←Finset.sum_fiberwise_of_maps_to (s:=Finset.range m) (t:=Finset.range g)
    (g:=fun j=>j/k) (fun j hj=>Finset.mem_range.mpr (hmap j (Finset.mem_range.mp hj))) F]
  calc
    _ ≤ ∑ i∈Finset.range g, |∑ j∈(Finset.range m).filter (fun j=>j/k=i), F j| := by
      simpa only [←Real.norm_eq_abs] using norm_sum_le _ _
    _ ≤ ∑ _i∈Finset.range g,b := Finset.sum_le_sum fun i _=>h i
    _ = _ := by simp [nsmul_eq_mul]

end ChaosF.Proofs
