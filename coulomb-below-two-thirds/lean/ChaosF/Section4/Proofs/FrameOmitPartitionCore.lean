module
public import ChaosF.Section4.Proofs.FrameFineGeometry
public import ChaosF.Section4.Proofs.FrameFineReindex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical MeasureTheory
open scoped Interval

noncomputable def frameOmitCount (l te : ℝ) : ℕ := ⌈te/l⌉₊
noncomputable def frameOmitStart (l : ℝ) (j : ℕ) : ℝ := (j:ℝ)*l
noncomputable def frameOmitEnd (l te : ℝ) (j : ℕ) : ℝ := min ((j+1)*l) te

noncomputable def frameOmitEndPoint (l te : ℝ) (j : ℕ) : ℝ := min ((j:ℝ)*l) te

theorem frame_omit_endpoints_num {l te : ℝ} (hl : 0<l) (ht : 0≤te) :
    frameOmitEndPoint l te 0=0 ∧ frameOmitEndPoint l te (frameOmitCount l te)=te ∧
    (∀ j<frameOmitCount l te, frameOmitEndPoint l te j=frameOmitStart l j ∧
      frameOmitEndPoint l te (j+1)=frameOmitEnd l te j) ∧
    ∀ j,frameOmitEndPoint l te j∈Icc 0 te := by
  refine ⟨?_,?_,?_,?_⟩
  · simp [frameOmitEndPoint,ht]
  · have h := (div_le_iff₀ hl).mp (Nat.le_ceil (te/l))
    exact min_eq_right h
  · intro j hj
    have hlt : (j:ℝ)<te/l := by
      by_contra! hh
      have hc := Nat.ceil_le.mpr hh
      exact (not_le.mpr hj) hc
    refine ⟨min_eq_left ((lt_div_iff₀ hl).mp hlt).le,?_⟩
    simp [frameOmitEndPoint,frameOmitEnd]
  · intro j
    exact ⟨le_min (by positivity) ht,min_le_right _ _⟩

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
theorem frame_omit_block_integral_num (l H te : ℝ) (k : ℕ) (hl : 0<l) (hk : 0<k)
    (hH : H=(k:ℝ)*l) (hte : 0≤te) (f : ℕ→ℝ→ℝ)
    (hint : ∀ g,IntervalIntegrable (f g) volume 0 te) :
    ∑ j∈range (frameOmitCount l te),∫ u in (frameOmitStart l j)..(frameOmitEnd l te j),f (j/k) u =
    ∑ g∈range (frameOmitCount H te),∫ u in (frameOmitStart H g)..(frameOmitEnd H te g),f g u := by
  have hHp : 0<H := by rw [hH]; positivity
  have hmap : ∀ j∈range (frameOmitCount l te),j/k∈range (frameOmitCount H te) := by
    intro j hj
    exact mem_range.mpr (frame_fine_slot l H te k hl hH hk j (mem_range.mp hj))
  rw [←Finset.sum_fiberwise_of_maps_to hmap]
  apply sum_congr rfl
  intro g hg
  have hg' := mem_range.mp hg
  let n := frameOmitCount l te
  let p := min k (n-g*k)
  let ep := fun j=>frameOmitEndPoint l te (g*k+j)
  let P := fun t=>∫ u in (0:ℝ)..t,f g u
  have hclip : ep 0=frameOmitStart H g ∧ ep p=frameOmitEnd H te g := by
    have h := frame_fine_clipped_group l H te k g hl hk hH hg'
    exact ⟨by simpa [ep,frameOmitEndPoint,frameOmitStart] using h.1,
      by simpa [ep,p,n,frameOmitCount,frameOmitEndPoint,frameOmitEnd,Nat.cast_add,Nat.cast_one] using h.2⟩
  have he (i : ℕ) (hi : i<p) :
      (∫ u in (frameOmitStart l (g*k+i))..(frameOmitEnd l te (g*k+i)),f ((g*k+i)/k) u)=P (ep (i+1))-P (ep i) := by
    obtain ⟨hn,hgq⟩ := frame_fine_local_index n k g hk i hi
    have hend := (frame_omit_endpoints_num hl hte).2.2.1 (g*k+i) hn
    have ht := frame_fine_interval l te hl hte (g*k+i) hn
    rw [hgq,←hend.1,←hend.2]
    have heq : frameOmitEndPoint l te (g*k+i+1)=ep (i+1) := by simp [ep,Nat.add_assoc]
    rw [heq]
    apply frame_omit_primitive hte
    · exact ((frame_omit_endpoints_num hl hte).2.2.2 _).1
    · rw [hend.1,←heq,hend.2]
      simpa [frameOmitStart,frameOmitEnd,Nat.cast_add,Nat.cast_one] using ht.2.1
    · exact ((frame_omit_endpoints_num hl hte).2.2.2 _).2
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
    (by simpa [frameOmitStart] using ht.1)
    (by simpa [frameOmitStart,frameOmitEnd,Nat.cast_add,Nat.cast_one] using ht.2.1)
    (by simpa [frameOmitEnd,Nat.cast_add,Nat.cast_one] using ht.2.2.1) (hint g)

/-- The clipped intervals cover exactly the observed prefix. -/
theorem frame_omit_full_partition_num {l te : ℝ} (hl : 0<l) (ht : 0≤te) (f : ℝ→ℝ)
    (hf : IntervalIntegrable f volume 0 te) :
    ∑ j∈range (frameOmitCount l te),∫ u in (frameOmitStart l j)..(frameOmitEnd l te j),f u=∫ u in (0:ℝ)..te,f u := by
  let P := fun t=>∫ u in (0:ℝ)..t,f u
  obtain ⟨h0,hend,hmid,hmem⟩ := frame_omit_endpoints_num hl ht
  have he (j : ℕ) (hj : j∈range (frameOmitCount l te)) :
      (∫ u in (frameOmitStart l j)..(frameOmitEnd l te j),f u)=P (frameOmitEndPoint l te (j+1))-P (frameOmitEndPoint l te j) := by
    have hm := hmid j (mem_range.mp hj)
    have h := frame_fine_interval l te hl ht j (mem_range.mp hj)
    rw [hm.1,hm.2]
    exact frame_omit_primitive ht
      (by simpa [frameOmitStart] using h.1)
      (by simpa [frameOmitStart,frameOmitEnd,Nat.cast_add,Nat.cast_one] using h.2.1)
      (by simpa [frameOmitEnd,Nat.cast_add,Nat.cast_one] using h.2.2.1) hf
  rw [sum_congr rfl he]
  have htel : (∑ j∈range (frameOmitCount l te),(P (frameOmitEndPoint l te (j+1))-P (frameOmitEndPoint l te j)))=
      P (frameOmitEndPoint l te (frameOmitCount l te))-P (frameOmitEndPoint l te 0) :=
    Finset.sum_range_sub (fun j=>P (frameOmitEndPoint l te j)) (frameOmitCount l te)
  rw [htel,h0,hend]
  simp [P]

theorem frame_omit_nominal_count_num {l h T te : ℝ} (hh : 0<h) (hh₁ : h≤1)
    (hl : l∈Icc (h/2) h) (hte : te∈Icc 0 T) :
    (frameOmitCount l te:ℝ)*h≤2*(T+1) := by
  have hp : 0<l := (half_pos hh).trans_le hl.1
  have hceil := Nat.ceil_lt_add_one (div_nonneg hte.1 hp.le)
  have hmul := (lt_div_iff₀ hp).mp (show (frameOmitCount l te:ℝ)<(te+l)/l by
    rw [add_div,div_self hp.ne']; exact hceil)
  have h := mul_le_mul_of_nonneg_left hl.1 (show 0≤(frameOmitCount l te:ℝ) by positivity)
  nlinarith only [hmul,h,hte.2,hl.2,hh₁]


theorem frame_omit_block_floor (j k : ℕ) (h H : ℝ) (hh : 0<h) (hk : 0<k) (hH : H=(k:ℝ)*h) :
    ⌊(j:ℝ)*h/H⌋₊=j/k := by
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  rw [hH,show (j:ℝ)*h/((k:ℝ)*h)=(j:ℝ)/k by field_simp]
  apply (Nat.floor_eq_iff (div_nonneg (Nat.cast_nonneg _) hk'.le)).mpr
  constructor
  · exact (le_div_iff₀ hk').mpr (by exact_mod_cast Nat.div_mul_le_self j k)
  · apply (div_lt_iff₀ hk').mpr
    have hm := Nat.mod_lt j hk
    have he := Nat.div_add_mod j k
    have h : j<(j/k+1)*k := by
      rw [Nat.add_mul,one_mul,mul_comm (j/k) k]
      omega
    exact_mod_cast h


end ChaosF.Proofs
