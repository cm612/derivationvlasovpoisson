module

public import ChaosF.Section9.Proofs.LngAPartCross
public import ChaosF.Section9.Proofs.LngCTargetPortion

/-! The partner impulse up to attainment of a level. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set Classical

theorem lngC_part_level {N : ℕ} (_hN : 2≤N) {D : Block N} (ht : 0 ≤ D.tf)
    {H : Entries N} (hH : IsHistory D H) (R : lngC_PartRegular D H) (i : Fin N)
    (hi : i∉D.O) (ho : ¬ Sec D i) (x a b M v U : ℝ) (hx : x∈Icc xe xD) (ha : a ≤ -x)
    (hm : M ≤ 261/1000+x+lngC_part_δ) (hu : sc (-v-lngC_part_δ) N ≤ U)
    (stop : Fin N → ℝ) (hb : b = -xD ∨ (b ≤ -xDd ∧ stop = stopD D H))
    (he : lngC_PartEstimate D H a b M v i) :
    partI D H stop U (min D.tf (att D H (sc x N) i)) i ≤ (N:ℝ)^(-lngC_part_δ)*sc x N := by
  let t := min (min D.tf (att D H (sc x N) i)) (entry D H i)
  let V (u : ℝ) := Finset.univ.filter (fun j =>
    j ≠ i ∧ j ∉ cur D H u ∧ u ≤ stop j ∧ D.r u i j ≤ sc xb N ∧ U ≤ D.w u i j)
  have ht₀ : t ∈ Icc 0 D.tf := ⟨le_min (le_min ht (lngC_target_att_nonneg H i ht x))
    (lngA_entry_nonneg D ht H hH.range i), (min_le_left _ _).trans (min_le_left _ _)⟩
  have hti : t ≤ entry D H i := min_le_right _ _
  change (∫ u in (0:ℝ)..t, ∑ j ∈ V u, D.F u i j) ≤ _
  refine he x hm t ht₀ hti V ?_
  intro u hv j hj
  obtain ⟨_, hjc, hstop, hr, hw⟩ := (Finset.mem_filter.mp hj).2
  have huD : u ∈ Icc 0 D.tf := ⟨hv.1, hv.2.trans ht₀.2⟩
  have hjentry : u < entry D H j := lngB_entry_of_not_mem_cur D H huD hjc
  have hientry := hv.2.trans hti
  have hjO : j ∉ D.O := by
    intro h
    have hneg : u < 0 := by simpa only [entry, if_pos h] using hjentry
    exact (not_lt_of_ge hv.1) hneg
  have htarget : lngC_PartTrack D i u a :=
    R.level u huD i hientry ho x hx (hv.2.trans ((min_le_left _ _).trans (min_le_right _ _))) a ha
  have hsrc := lngA_part_source R huD hjentry.le (b := b) (fun hsec => by
    rcases hb with hb | ⟨hb, hEq⟩
    · simpa only [hb, if_neg hsec] using R.full u huD j hjentry.le
    · have hxDd : xDd ∈ Icc xe xD := by norm_num [mem_Icc, xDd, xe, xD, eta]
      rw [hEq, stopD, if_neg hsec] at hstop
      exact R.level u huD j hjentry.le hsec xDd hxDd hstop b hb)
  exact ⟨hjO, hjentry.le, htarget, hsrc, hr, hu.trans hw, R.speed u huD i j hi hjO hientry hjentry.le⟩

end ChaosF.Proofs
