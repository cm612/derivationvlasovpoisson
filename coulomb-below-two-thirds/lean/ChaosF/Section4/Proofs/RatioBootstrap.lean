module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Instances.Real.Lemmas
public import ChaosF.MathlibImports

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical

/-- A simultaneous prefix bootstrap over finitely many continuous
nonnegative ratios. A strict improve-on-prefix estimate implies the
weak threshold throughout the interval. No ordering of the labels is
used. -/
theorem ratio_finite_bootstrap {ι : Type*} (S : Finset ι) (a b : ℝ) (hab : a≤b)
    (R : ι → ℝ → ℝ) (hcont : ∀ i∈S, ContinuousOn (R i) (Icc a b))
    (hstart : ∀ i∈S,R i a=0)
    (himprove : ∀ t∈Icc a b,(∀ u∈Icc a t,∀ i∈S,R i u≤1/2) →
      ∀ i∈S,R i t<1/2) :
    ∀ t∈Icc a b,∀ i∈S,R i t≤1/2 := by
  classical
  let Bad : Set ℝ := Icc a b ∩ (⋃ i∈S, {t | 1/2≤R i t})
  have hBad : IsCompact Bad := by
    have he : Bad = ⋃ i∈S, {t∈Icc a b | 1/2≤R i t} := by ext t; simp [Bad]
    rw [he]
    apply isCompact_biUnion S
    intro i hi
    let clamp := fun t : ℝ => max a (min t b)
    have hc : Continuous (fun t => R i (clamp t)) := (hcont i hi).comp_continuous
      (continuous_const.max (continuous_id.min continuous_const)) (fun _ => ⟨le_max_left _ _,max_le hab (min_le_right _ _)⟩)
    have he' : {t∈Icc a b | 1/2≤R i t} = Icc a b ∩ {t | 1/2≤R i (clamp t)} := by
      ext t
      constructor
      · rintro ⟨ht,hR⟩
        exact ⟨ht,by simpa [clamp,min_eq_left ht.2,max_eq_right ht.1] using hR⟩
      · rintro ⟨ht,hR⟩
        exact ⟨ht,by simpa [clamp,min_eq_left ht.2,max_eq_right ht.1] using hR⟩
    rw [he']
    exact isCompact_Icc.inter_right (isClosed_le continuous_const hc)
  have hnot : Bad=∅ := by
    by_contra hne
    obtain ⟨t,ht,hmin⟩ := hBad.exists_isLeast (Set.nonempty_iff_ne_empty.mpr hne)
    have htI := ht.1
    have htbad : ∃ i∈S, 1/2≤R i t := by
      obtain ⟨i,hi⟩ := mem_iUnion.mp ht.2
      obtain ⟨hS,hh⟩ := mem_iUnion.mp hi
      exact ⟨i,hS,hh⟩
    have hpre_strict (u : ℝ) (hu : u∈Icc a t) (hut : u<t) (i : ι) (hi : i∈S) : R i u<1/2 := by
      by_contra! hh
      have huB : u∈Bad := ⟨⟨hu.1,hu.2.trans htI.2⟩,mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,hh⟩⟩⟩
      exact (not_lt_of_ge (hmin huB)) hut
    have ht_ne : t≠a := by
      intro he
      obtain ⟨i,hi,hhi⟩ := htbad
      rw [he,hstart i hi] at hhi
      norm_num at hhi
    have htgt : a<t := lt_of_le_of_ne htI.1 ht_ne.symm
    have htweak (i : ι) (hi : i∈S) : R i t≤1/2 := by
      by_contra! hgt
      have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl htI.2
      have hIV := intermediate_value_Icc htgt.le ((hcont i hi).mono hsub)
      have hx : (1/2:ℝ) ∈ Icc (R i a) (R i t) := by rw [hstart i hi]; exact ⟨by norm_num,hgt.le⟩
      obtain ⟨v,hv,heq⟩ := hIV hx
      have hvt : v<t := lt_of_le_of_ne hv.2 (fun he => by rw [he] at heq; linarith)
      have hh := hpre_strict v hv hvt i hi
      linarith
    have hprefix : ∀ u∈Icc a t,∀ i∈S,R i u≤1/2 := by
      intro u hu i hi
      rcases lt_or_eq_of_le hu.2 with h|rfl
      · exact (hpre_strict u hu h i hi).le
      · exact htweak i hi
    obtain ⟨i,hi,hiB⟩ := htbad
    exact (not_lt_of_ge hiB) (himprove t htI hprefix i hi)
  intro t ht i hi
  by_contra! hh
  have h : t∈Bad := ⟨ht,mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,hh.le⟩⟩⟩
  rw [hnot] at h
  exact h
end ChaosF.Proofs
