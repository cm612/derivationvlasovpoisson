module

public import ChaosF.Section9.Proofs.LngCLateContact
public import ChaosF.Section9.Proofs.LngCLateWitness

/-! # A late source at a given speed either has a witness or belongs to the small residue -/

@[expose] public section
namespace ChaosF.Proofs
open S3 (Block Entries VisitTest sc live)
open S9 Set Classical

theorem lngC_late_count {N : ℕ} (hN : 2 ≤ N) (habs : 2 ≤ sc lngC_part_δ N)
    {P : Pm} (hm : 2 ≤ P.m) (hk : P.κ ≤ lngC_part_δ) {D : Block N} {H : Entries N}
    (hs : SourceTests P D) (hbox : ∀ i, ‖D.γ 0 i‖ ≤ (N:ℝ)^2)
    (hmeet : lngA_LateMeet P D H) {i : Fin N} (hi : i ∉ D.O) (ho : ¬ Sec D i)
    {s t b y X z x : ℝ} (ht : t ≤ D.tf) (hr : D.tf ≤ 2 * sc xT N) (hstop : s ≤ min t (entry D H i))
    (hb : b ≤ y) {A : Finset VisitTest} {τ : VisitTest} (hτ : τ ∈ A) {v : ℝ}
    (hv : s + sc (xT+y-xD) N ≤ v) (hit : Hits P D τ v i)
    (hz : z ∈ Icc xe xD) (hx : x ∈ Icc 0 (-xVp z)) (hf : lngC_LateFew P D H t b A i) :
    ((Finset.univ.filter fun j => ∃ u ∈ Icc 0 s, j∈lngA_late_set D H i X u ∧
          D.w u i j ≤ sc (-x+2*lngC_part_δ) N).card:ℝ) ≤ 3*sc (261/1000+z-x-100*lngC_part_δ) N := by
  let U := sc (-x+2*lngC_part_δ) N
  let L := (live D.O fun l => ¬ Sec D l).filter fun l =>
    Near D (D.γ 0 i) (P.Lv N*sc (xT+xD) N) (P.Lv N*U) l ∧ lngC_LateWitness P D l
  let R := live D.O fun l => l ≠ i ∧ lngC_LateReached D H t l ∧ ¬lngC_LateWitness P D l ∧
    lngC_LateVisit P D b A i l
  obtain ⟨hU,hL⟩ := lngC_late_witness hN habs hm hk hs hbox i hz hx
  let a := 261/1000+z-x-100*lngC_part_δ
  have hR : (R.card:ℝ) ≤ sc a N :=
    le_trans hf (dps_sc_mono (by omega) (lngC_late_margin hz hx).2.2.1)
  have hsum : ((L ∪ R).card:ℝ) ≤ (L.card:ℝ) + R.card := by exact_mod_cast Finset.card_union_le _ _
  have hbd : ((L ∪ R).card:ℝ) ≤ 3*sc a N := by
    change (L.card:ℝ) ≤ sc a N at hL
    linarith only [hL,hR,hsum,dps_sc_pos hN a]
  apply le_trans _ hbd
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro l hl
  obtain ⟨u,hu,hj,hw⟩ := (Finset.mem_filter.mp hl).2
  obtain ⟨hne,hreach,hnear,hh⟩ := lngC_late_contact hN hmeet hi ho ht hr hstop hb hU hτ hv hit hu hj hw
  by_cases h : lngC_LateWitness P D l
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨lngC_part_live.mpr ⟨hreach.1,hreach.2.1⟩,hnear,h⟩)
  exact Finset.mem_union_right _ (lngC_part_live.mpr ⟨hreach.1,hne,hreach,h,hh⟩)

end ChaosF.Proofs
