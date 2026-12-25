module
public import ChaosF.Section4.Proofs.FrameFineGeometry
public import ChaosF.Section4.Proofs.FrameFineReindex
public import ChaosF.Section4.Proofs.FrameNearPartition
public import ChaosF.Section4.Proofs.ContactBlockPartition

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical MeasureTheory
open scoped Interval

/-- A primitive on the fixed prefix can be used on all of its clipped
subintervals, including the final one. -/
theorem frame_omit_primitive {te a b : ℝ} {f : ℝ→ℝ}
    (hte : 0≤te) (ha : 0≤a) (hab : a≤b) (hbt : b≤te)
    (hf : IntervalIntegrable f volume 0 te) :
    (∫ u in a..b,f u)=(∫ u in (0:ℝ)..b,f u)-(∫ u in (0:ℝ)..a,f u) := by
  have hI := (intervalIntegrable_iff_integrableOn_Icc_of_le hte).mp hf
  have h₁ : IntervalIntegrable f volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ha).mpr (hI.mono_set (Icc_subset_Icc le_rfl (hab.trans hbt)))
  have h₂ : IntervalIntegrable f volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hI.mono_set (Icc_subset_Icc ha hbt))
  linarith [intervalIntegral.integral_add_adjacent_intervals h₁ h₂]

set_option maxHeartbeats 700000 in
/-- Integrate a block-dependent function on the fine partition. Each
fine step uses the same fixed block function f(g) on its whole
interval. The exact nesting removes any need to compare signed
per-step sums in absolute value. -/
theorem frame_omit_block_integral (l H te : ℝ) (k : ℕ) (hl : 0<l) (hk : 0<k)
    (hH : H=(k:ℝ)*l) (hte : 0≤te) (f : ℕ→ℝ→ℝ)
    (hint : ∀ g,IntervalIntegrable (f g) volume 0 te) :
    ∑ j∈range (nSteps l te),∫ u in (startOf l j)..(endOf l te j),f (j/k) u =
    ∑ g∈range (nSteps H te),∫ u in (startOf H g)..(endOf H te g),f g u := by
  have hHp : 0<H := by rw [hH]; positivity
  have hmap : ∀ j∈range (nSteps l te),j/k∈range (nSteps H te) := by
    intro j hj
    exact mem_range.mpr (frame_fine_slot l H te k hl hH hk j (mem_range.mp hj))
  rw [←Finset.sum_fiberwise_of_maps_to hmap]
  apply sum_congr rfl
  intro g hg
  have hg' := mem_range.mp hg
  let n := nSteps l te
  let p := min k (n-g*k)
  let ep := fun j=>frameNearEnd l te (g*k+j)
  let P := fun t=>∫ u in (0:ℝ)..t,f g u
  have hclip : ep 0=startOf H g ∧ ep p=endOf H te g := by
    have h := frame_fine_clipped_group l H te k g hl hk hH hg'
    exact ⟨by simpa [ep,frameNearEnd,startOf] using h.1,
      by simpa [ep,p,n,nSteps,frameNearEnd,endOf,Nat.cast_add,Nat.cast_one] using h.2⟩
  have he (i : ℕ) (hi : i<p) :
      (∫ u in (startOf l (g*k+i))..(endOf l te (g*k+i)),f ((g*k+i)/k) u)=P (ep (i+1))-P (ep i) := by
    obtain ⟨hn,hgq⟩ := frame_fine_local_index n k g hk i hi
    have hend := (frame_near_endpoints hl hte).2.2.1 (g*k+i) hn
    have ht := frame_fine_interval l te hl hte (g*k+i) hn
    rw [hgq,←hend.1,←hend.2]
    have heq : frameNearEnd l te (g*k+i+1)=ep (i+1) := by simp [ep,Nat.add_assoc]
    rw [heq]
    apply frame_omit_primitive hte
    · exact ((frame_near_endpoints hl hte).2.2.2 _).1
    · rw [hend.1,←heq,hend.2]
      simpa [startOf,endOf,Nat.cast_add,Nat.cast_one] using ht.2.1
    · exact ((frame_near_endpoints hl hte).2.2.2 _).2
    · exact hint g
  rw [frame_fine_reindex _ k g hk]
  change ∑ i∈range p, _ = _
  rw [sum_congr rfl (fun i hi=>he i (mem_range.mp hi))]
  have htel : (∑ i∈range p,(P (ep (i+1))-P (ep i)))=P (ep p)-P (ep 0) :=
    Finset.sum_range_sub (fun i=>P (ep i)) p
  rw [htel,hclip.1,hclip.2]
  symm
  have ht := frame_fine_interval H te hHp hte g hg'
  exact frame_omit_primitive hte
    (by simpa [startOf] using ht.1)
    (by simpa [startOf,endOf,Nat.cast_add,Nat.cast_one] using ht.2.1)
    (by simpa [endOf,Nat.cast_add,Nat.cast_one] using ht.2.2.1) (hint g)

theorem frame_omit_inner_J {N : ℕ} (R : Run N) (E : Env) (Z : ℝ→Config N) (te : ℝ) (j : ℕ)
    (hni : 0<nInner E.T N) (hno : 0<nOuter E.T N) (hl : 0<innerLen E.T N)
    (hpart₁ : blockLen E.T N=(nOuter E.T N:ℝ)*outerLen E.T N)
    (hpart₂ : outerLen E.T N=(nInner E.T N:ℝ)*innerLen E.T N) :
    (R.inner E Z te j).J=R.U E Z te (j/(nOuter E.T N*nInner E.T N)) := by
  have hk := Nat.mul_pos hno hni
  have hpart : blockLen E.T N=((nOuter E.T N*nInner E.T N:ℕ):ℝ)*innerLen E.T N := by
    rw [hpart₁,hpart₂,Nat.cast_mul]; ring
  change R.U E Z te ⌊startOf (innerLen E.T N) j/blockLen E.T N⌋₊=_
  rw [show startOf (innerLen E.T N) j=(j:ℝ)*innerLen E.T N from rfl,
    contact_block_floor j _ _ _ hl hk hpart]

end ChaosF.Proofs
