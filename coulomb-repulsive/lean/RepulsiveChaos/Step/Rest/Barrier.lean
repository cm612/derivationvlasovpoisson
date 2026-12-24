module
public import RepulsiveChaos.Setting.Basic
public import Mathlib.Topology.Order.Compact

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- Finite-edge first-exit argument in either direction. The improvement
is required only on the actual unordered prefix, not on the full step. -/
theorem finite_prefix_barrier {ι : Type*} (E : Finset ι) (a b l : ℝ) (hab : a ≤ b)
    (hl : l=a ∨ l=b) (f : ι → ℝ → ℝ)
    (hc : ∀ e ∈ E,ContinuousOn (f e) (Icc a b))
    (hstart : ∀ e ∈ E,f e l=0)
    (himprove : ∀ t ∈ Icc a b,
        (∀ v ∈ uIcc l t,∀ e ∈ E,f e v ≤ 1/2) → ∀ e ∈ E,f e t ≤ 1/4) :
    ∀ t ∈ Icc a b,∀ e ∈ E,f e t < 1/2 := by
  let B : Set ℝ := ⋃ e ∈ E,{t ∈ Icc a b | 1/2 ≤ f e t}
  have hB : IsCompact B := by
    apply E.isCompact_biUnion
    intro e he
    let g := fun t : ℝ => f e (max a (min t b))
    have hclamp (t : ℝ) : max a (min t b) ∈ Icc a b :=
      ⟨le_max_left _ _,max_le hab (min_le_right _ _)⟩
    have hg : Continuous g := (hc e he).comp_continuous (continuous_const.max (continuous_id.min continuous_const)) hclamp
    have hEq : {t ∈ Icc a b | 1/2 ≤ f e t} = Icc a b ∩ g ⁻¹' Ici (1/2) := by
      ext t
      constructor <;> intro ht
      · exact ⟨ht.1,by simpa [g,min_eq_left ht.1.2,max_eq_right ht.1.1] using ht.2⟩
      · exact ⟨ht.1,by simpa [g,min_eq_left ht.1.2,max_eq_right ht.1.1] using ht.2⟩
    rw [hEq]
    exact isCompact_Icc.inter_right (isClosed_Ici.preimage hg)
  have hBmem (t : ℝ) : t ∈ B ↔ t ∈ Icc a b ∧ ∃ e ∈ E, 1/2 ≤ f e t := by
    simp only [B,Set.mem_iUnion,Set.mem_setOf_eq]
    aesop
  intro t ht e he
  by_contra! hbad
  have hnon : B.Nonempty := ⟨t,(hBmem t).mpr ⟨ht,e,he,hbad⟩⟩
  rcases hl with hl|hl
  · subst l
    obtain ⟨τ,hτ⟩ := hB.exists_isLeast hnon
    obtain ⟨hτI,j,hj,hjbad⟩ := (hBmem τ).mp hτ.1
    have hgood : ∀ v ∈ uIcc a τ,∀ i ∈ E,f i v ≤ 1/2 := by
      rw [uIcc_of_le hτI.1]
      intro v hv i hi
      by_contra! hb'
      have hvI : v ∈ Icc a b := ⟨hv.1,hv.2.trans hτI.2⟩
      have hs' : (1/2:ℝ) ∈ Icc (f i a) (f i v) := ⟨by rw [hstart i hi]; norm_num,hb'.le⟩
      obtain ⟨w,hw,hw'⟩ := intermediate_value_Icc hv.1 ((hc i hi).mono (fun z hz => ⟨hz.1,hz.2.trans hvI.2⟩)) hs'
      have hwB : w ∈ B := (hBmem w).mpr ⟨⟨hw.1,hw.2.trans hvI.2⟩,i,hi,by rw [hw']⟩
      have heq : w=v := le_antisymm hw.2 ((hv.2.trans (hτ.2 hwB)))
      rw [heq] at hw'
      linarith
    linarith [himprove τ hτI hgood j hj]
  · subst l
    obtain ⟨τ,hτ⟩ := hB.exists_isGreatest hnon
    obtain ⟨hτI,j,hj,hjbad⟩ := (hBmem τ).mp hτ.1
    have hgood : ∀ v ∈ uIcc b τ,∀ i ∈ E,f i v ≤ 1/2 := by
      rw [uIcc_of_ge hτI.2]
      intro v hv i hi
      by_contra! hb'
      have hvI : v ∈ Icc a b := ⟨hτI.1.trans hv.1,hv.2⟩
      have hs' : (1/2:ℝ) ∈ Icc (f i b) (f i v) := ⟨by rw [hstart i hi]; norm_num,hb'.le⟩
      obtain ⟨w,hw,hw'⟩ := intermediate_value_Icc' hv.2 ((hc i hi).mono (fun z hz => ⟨hvI.1.trans hz.1,hz.2⟩)) hs'
      have hwB : w ∈ B := (hBmem w).mpr ⟨⟨hvI.1.trans hw.1,hw.2⟩,i,hi,by rw [hw']⟩
      have heq : w=v := le_antisymm ((hτ.2 hwB).trans hv.1) hw.1
      rw [heq] at hw'
      linarith
    linarith [himprove τ hτI hgood j hj]

end RepulsiveChaos.StepRest
