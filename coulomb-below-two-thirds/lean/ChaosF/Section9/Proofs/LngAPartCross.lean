module

public import ChaosF.Section9.Proofs.LngCPartRegular
public import ChaosF.Section9.Proofs.LngAPartSlow
public import ChaosF.Section9.Proofs.LngBExtSplit

/-! # The unentered partner contribution to the close impulse -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc eH)
open S9 Set Classical

lemma lngA_part_source {N : ℕ} {D : Block N} {H : Entries N} (R : lngC_PartRegular D H)
    {u : ℝ} (hu : u ∈ Icc 0 D.tf) {j : Fin N} (hj : u ≤ entry D H j)
    {b : ℝ} (ho : ¬ Sec D j → lngC_PartTrack D j u b) :
    lngC_PartTrack D j u b ∨ Sec D j ∧ lngC_PartTrack D j u (-xDm) ∨
      Strong D j ∧ lngC_PartTrack D j u (-xf) := by
  by_cases hsec : Sec D j
  · by_cases hstrong : Strong D j
    · exact Or.inr (Or.inr ⟨hstrong, by simpa only [ite_eq_left hsec] using R.full u hu j hj⟩)
    · exact Or.inr (Or.inl ⟨hsec, R.mild u hu j hj hsec hstrong⟩)
  · exact Or.inl (ho hsec)

theorem lngA_part_cross {N : ℕ} (hN : 2≤N) {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N)
    (hD : S9.Physical D T pad f) (H : Entries N) (hH : IsHistory D H)
    (R : lngC_PartRegular D H) (i : Fin N) (hi : i∉D.O)
    (he : lngC_PartEstimate D H (if Sec D i then -xf else -xD) (-xD) (261/1000+eH) (-xr) i) :
    crossP D H D.tf i ≤ (N:ℝ)^(-lngC_part_δ)*sc eH N := by
  classical
  let t := min D.tf (entry D H i)
  let V := fun u => Finset.univ.filter (fun j => j ∉ grp D i ∧ j ∉ cur D H u ∧ D.r u i j ≤ sc xb N)
  have ht : t ∈ Icc 0 D.tf := ⟨le_min hD.range.1
    (lngA_entry_nonneg D hD.range.1 H hH.range i), min_le_left _ _⟩
  have hti : t ≤ entry D H i := min_le_right _ _
  have hN₁ : 1 ≤ N := by omega
  change (∫ u in (0:ℝ)..t, ∑ j ∈ V u, D.F u i j) ≤ _
  refine he eH (by linarith [lngC_part_δ_pos]) t ht hti V ?_
  intro u hu j hj
  obtain ⟨hjg, hjc, hjr⟩ := (Finset.mem_filter.mp hj).2
  have huD : u ∈ Icc 0 D.tf := ⟨hu.1, hu.2.trans ht.2⟩
  have hju : u < entry D H j := lngB_entry_of_not_mem_cur D H huD hjc
  have hiu : u ≤ entry D H i := hu.2.trans hti
  have hjO : j ∉ D.O := by
    intro h
    have hju' : u < 0 := by simpa only [entry, ite_eq_left h] using hju
    exact (not_lt_of_ge hu.1) hju'
  have hsrc := lngA_part_source R huD hju.le
    (b := -xD) (fun hsec => by simpa only [ite_eq_right hsec] using R.full u huD j hju.le)
  have hmove (k : Fin N) (hk : u ≤ entry D H k) (s : ℝ) (hs : s ∈ Icc 0 u) :
      ‖(D.γ s k).2-(D.γ 0 k).2‖ ≤ sc xr N := by
    have hscale : sc (xr-2*lngC_part_δ) N ≤ sc xr N :=
      dps_sc_mono hN₁ (by linarith [lngC_part_δ_pos])
    exact (R.motion s ⟨hs.1, hs.2.trans huD.2⟩ k (hs.2.trans hk)).trans
      ((div_le_self (dps_sc_pos hN _).le (by norm_num)).trans hscale)
  have hslow := lngA_part_slow hN D hD u huD i j (hmove i hiu) (hmove j hju.le) hjg hjr
  refine ⟨hjO, hju.le, R.full u huD i hiu, hsrc, hjr, ?_, R.speed u huD i j hi hjO hiu hju.le⟩
  exact (dps_sc_mono hN₁ (by linarith [lngC_part_δ_pos])).trans hslow

end ChaosF.Proofs
