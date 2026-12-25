module

public import ChaosF.Section9.Proofs.LngCLateBin
public import ChaosF.Section9.Proofs.LngALateDifference

/-! # Project a post-attainment contact onto both reference visits -/

@[expose] public section
namespace ChaosF.Proofs
open S3 (Block Entries VisitTest sc live)
open S9 Set Classical

theorem lngC_late_contact {N : ℕ} (hN : 2 ≤ N) {P : Pm} {D : Block N} {H : Entries N}
    (hm : lngA_LateMeet P D H) {i : Fin N} (hi : i ∉ D.O) (ho : ¬ Sec D i)
    {s t b y X U : ℝ} (ht : t ≤ D.tf) (hr : D.tf ≤ 2 * sc xT N) (hs : s ≤ min t (entry D H i))
    (hb : b ≤ y) (hU : sc xVd N ≤ U) {A : Finset VisitTest}
    {τ : VisitTest} (hτ : τ ∈ A) {v : ℝ} (hv : s + sc (xT+y-xD) N ≤ v)
    (hit : Hits P D τ v i) {l : Fin N} {u : ℝ} (hu : u ∈ Icc 0 s)
    (hl : l ∈ lngA_late_set D H i X u) (hw : D.w u i l ≤ U) :
    l ≠ i ∧ lngC_LateReached D H t l ∧
      Near D (D.γ 0 i) (P.Lv N*sc (xT+xD) N) (P.Lv N*U) l ∧ lngC_LateVisit P D b A i l := by
  have hut := hu.2.trans (le_min_iff.mp hs).1
  have huD : u ∈ Icc 0 D.tf := ⟨hu.1,hut.trans ht⟩
  have hu' : u ∈ Icc 0 (2 * sc xT N) := ⟨hu.1,huD.2.trans hr⟩
  obtain ⟨hne,hc,ha,hd,_⟩ := (Finset.mem_filter.mp hl).2
  have hlo : l ∉ D.O := fun h => hc (Finset.mem_union_left _ h)
  have he : u ≤ entry D H l :=
    (lt_of_not_ge fun h => hc ((lngB_mem_cur D H l huD).mpr h)).le
  have hl' : ¬ Sec D l := by
    intro h
    rw [stopD,if_pos h] at ha
    linarith only [ha,huD.2]
  rw [stopD,if_neg hl'] at ha
  have hg := hm.contact u huD i l hi hlo (hu.2.trans (le_min_iff.mp hs).2) he hd xD
    (by norm_num [mem_Icc,xDd,xD,xf,eta])
  obtain ⟨hp,hw₁,hw₂⟩ := hg (by
    intro j hj
    simp only [mem_insert_iff,mem_singleton_iff] at hj
    rcases hj with rfl | rfl
    · exact Or.inr ⟨ho,Or.inl le_rfl⟩
    · exact Or.inr ⟨hl',Or.inl le_rfl⟩)
  have hsep : sc (xT+b-xD) N ≤ |u-v| := by
    have hh : sc (xT+b-xD) N ≤ sc (xT+y-xD) N := dps_sc_mono (by omega) (by linarith)
    linarith only [hh,hu.2,hv,neg_le_abs (u-v)]
  refine ⟨hne,⟨hlo,hl',u,⟨hu.1,hut⟩,he,ha⟩,⟨u,hu',?_,?_⟩,τ,hτ,v,u,hsep,hit,hu',hp,hw₁⟩
  · exact hp
  · exact hw₂ U hU (by linarith only [hw,hU,dps_sc_pos hN xVd])

end ChaosF.Proofs
