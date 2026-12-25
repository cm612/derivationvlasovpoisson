module

public import ChaosF.Section9.Proofs.LngAClosed
public import ChaosF.Section9.Proofs.LngBInhEncCentre
public import ChaosF.Section3.Proofs.MkRepsC

/-! # First marking time and the sparse level before marking -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc eW)
open S9 Set MeasureTheory Classical

variable {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}

lemma lngB_mark_current (D : Block N) (H : Entries N) {t : ℝ} (ht : t ∈ Icc 0 D.tf) :
    Current D H (cc_cnt H t) t := by
  exact ⟨cc_cnt_le H t, ht.1, ht.2, fun i hi => (cc_cnt_lt H t i hi).2, fun hlt => (cc_cnt_gt H t hlt).le⟩

lemma lngB_marked_nonneg (D : Block N) (H : Entries N) {n : ℕ} {u : ℝ} {j : Fin N} (hm : Marked D H n u j) : 0 ≤ u := by
  obtain ⟨n', -, u', hu', hcur, -⟩ := hm
  exact hcur.2.1.trans hu'

/-- **First marking time** (`lngB_mark_first`): a label marked at the time `t ∈ [0, tf]` of the prefix is marked at a least time
`t_j ∈ [0, t]`, and not at any earlier time. -/
theorem lngB_mark_first (D : Block N) (H : Entries N) (hD : Physical D T pad f) (hN : 2 ≤ N) (n : ℕ) {t : ℝ}
    (ht0 : 0 ≤ t) (htf : t ≤ D.tf) (j : Fin N) (hm : Marked D H n t j) :
    ∃ tj ∈ Icc 0 t, Marked D H n tj j ∧ ∀ u < tj, ¬ Marked D H n u j := by
  set K : Set ℝ := Icc 0 t ∩ {u | Marked D H n u j} with hKdef
  have hK' : K = (Icc 0 D.tf ∩ {u | Marked D H n u j}) ∩ Icc 0 t := by
    rw [hKdef]
    ext u
    simp only [mem_inter_iff, mem_setOf_eq, mem_Icc]
    constructor
    · rintro ⟨⟨h0, ht⟩, hmk⟩
      exact ⟨⟨⟨h0, ht.trans htf⟩, hmk⟩, h0, ht⟩
    · rintro ⟨⟨⟨h0, -⟩, hmk⟩, h0', ht⟩
      exact ⟨⟨h0', ht⟩, hmk⟩
  have hcl : IsClosed K := by
    rw [hK']
    exact (lngA_closed_marked D hD hN H n j).inter isClosed_Icc
  have hcpt : IsCompact K := isCompact_Icc.of_isClosed_subset hcl inter_subset_left
  have hne : K.Nonempty := ⟨t, ⟨⟨ht0, le_rfl⟩, hm⟩⟩
  have hmem : sInf K ∈ K := hcpt.sInf_mem hne
  obtain ⟨hI, hMk⟩ := hmem
  refine ⟨sInf K, hI, hMk, fun u hu hmk => ?_⟩
  have hu0 : 0 ≤ u := lngB_marked_nonneg D H hmk
  have hut : u ≤ t := hu.le.trans hI.2
  have hmemu : u ∈ K := ⟨⟨hu0, hut⟩, hmk⟩
  have hle : sInf K ≤ u := csInf_le hcpt.bddBelow hmemu
  linarith

section Level

variable (D : Block N) (H : Entries N)

/-- The current set at a time is the set of the groups entered before the count `cc_cnt`. -/
lemma lngB_mark_cur (hH : IsHistory D H) {t' : ℝ} (ht' : t' ∈ Icc 0 D.tf) :
    cur D H t' = before D H (cc_cnt H t') := by
  have key : ∀ i, i < H.len → (H.time i ≤ t' ↔ i < cc_cnt H t') := by
    intro i hi
    constructor
    · intro h
      by_contra hc
      push_neg at hc
      have hlt : cc_cnt H t' < H.len := lt_of_le_of_lt hc hi
      have h1 := cc_cnt_gt H t' hlt
      have h2 := hH.mono (cc_cnt H t') i hc hi
      linarith
    · intro h
      exact (cc_cnt_lt H t' i h).2
  unfold S9.cur S9.before
  ext x
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro (h | ⟨i, ⟨hi, hti⟩, hx⟩)
    · exact Or.inl h
    · have h1 := (key i hi).1 hti
      exact Or.inr ⟨i, lt_min h1 hi, hx⟩
  · rintro (h | ⟨i, hi, hx⟩)
    · exact Or.inl h
    · have hi1 : i < cc_cnt H t' := lt_of_lt_of_le hi (min_le_left _ _)
      have hi2 : i < H.len := lt_of_lt_of_le hi (min_le_right _ _)
      exact Or.inr ⟨i, ⟨hi2, (key i hi2).2 hi1⟩, hx⟩

end Level

theorem lngB_mark_level (D : Block N) (H : Entries N) (hH : IsHistory D H) (_hD : Physical D T pad f) (hN : 2 ≤ N)
    {n : ℕ} {t : ℝ} (hc : Current D H n t) (j : Fin N) {tj : ℝ} (htj : tj ≤ t)
    (hmin : ∀ u < tj, ¬ Marked D H n u j) (u : ℝ) (hu : u < tj) :
    Sparse.level (par D) (before D H n) (entry D H) D.γ u (Sparse.mark (par D).H 0 0 (D.γ 0 j)) ≤ (par D).Wr := by
  have hWr : 0 < (par D).Wr := (lngB_inh_enc_par_pos D hN).1
  have hHp : 0 < (par D).H := (lngB_inh_enc_par_pos D hN).2.1
  have htf : t ≤ D.tf := hc.2.2.1
  have hm : ∀ t' : ℝ, 0 ≤ t' → t' < t →
      Sparse.members (before D H n) (entry D H) t' = before D H (cc_cnt H t') := fun t' h0 h1 =>
    (lngB_members_prefix D H hH hc ⟨h0,h1⟩).trans (lngB_mark_cur D H hH ⟨h0, h1.le.trans htf⟩)
  have hcc_le : ∀ t' : ℝ, t' < t → cc_cnt H t' ≤ n := fun t' h1 =>
    cc_cnt_le_of H t' n hc.1 (fun hlt => h1.trans_le (hc.2.2.2.2 hlt))
  have hHne : (par D).H ≠ 0 := hHp.ne'
  have hu_t : u < t := hu.trans_le htj
  unfold Sparse.level
  apply csSup_le ⟨(par D).Wr, Or.inl (Or.inl (Set.mem_singleton _))⟩
  intro r hr
  by_contra hgt
  push_neg at hgt
  rcases hr with (hr | ⟨V, c, hcr, rfl⟩) | ⟨V, a, c, hcr, rfl⟩
  · rw [Set.mem_singleton_iff.1 hr] at hgt
    exact lt_irrefl _ hgt
  · -- first family
    obtain ⟨hsz, hR1, hlat, t', ht', hcrowd⟩ := hcr
    have ht0 : 0 ≤ t' := ht'.1
    have ht'u : t' ≤ u := ht'.2
    have ht't : t' < t := ht'u.trans_lt hu_t
    have hV : 0 < V := by
      obtain ⟨l, hl, -⟩ := hsz
      rw [hl]
      exact mul_pos (pow_pos two_pos l) hWr
    have hd : 0 ≤ ‖Sparse.mark (par D).H 0 0 (D.γ 0 j) - c‖ := norm_nonneg _
    have hclose : ‖Sparse.mark (par D).H 0 0 (D.γ 0 j) - c‖ ≤ 10000 * V := by
      have h1 : ‖Sparse.mark (par D).H 0 0 (D.γ 0 j) - c‖ / 1000 < V := by linarith
      rw [div_lt_iff₀ (by norm_num)] at h1
      linarith
    rw [hm t' ht0 ht't] at hcrowd
    have hMk : Marked D H n t' j := by
      unfold S9.Marked
      refine ⟨cc_cnt H t', hcc_le t' ht't, t', le_rfl, lngB_mark_current D H ⟨ht0, ht't.le.trans htf⟩, V, c, hsz,
        hlat, Or.inl ⟨hR1, hcrowd, hclose⟩⟩
    exact hmin t' (ht'u.trans_lt hu) hMk
  · -- second family
    obtain ⟨hsz, hR, hlat, ⟨n2, rfl⟩, t', ht'mem, ht'u, hcrowd⟩ := hcr
    have hHV : 0 < (par D).HV N V := by
      have hV : 0 < V := by
        obtain ⟨l, hl, -⟩ := hsz
        rw [hl]
        exact mul_pos (pow_pos two_pos l) hWr
      exact mkc_HV_pos (par D) N hHp (mkc_R1_pos (par D) N hN (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _)) hV
    have hV : 0 < V := by
      obtain ⟨l, hl, -⟩ := hsz
      rw [hl]
      exact mul_pos (pow_pos two_pos l) hWr
    have ha0 : 0 ≤ (n2 : ℝ) * (par D).HV N V := mul_nonneg (Nat.cast_nonneg _) hHV.le
    have ht0 : 0 ≤ t' := ha0.trans ht'mem.1
    have ht't : t' < t := ht'u.trans_lt hu_t
    rw [hm t' ht0 ht't] at hcrowd
    have hmk2 := mf_mark_eq (par D).H ((par D).HV N V) ((n2 : ℝ) * (par D).HV N V) hHne (D.γ 0 j)
    rw [← hmk2] at hgt
    have hq : 0 < (par D).HV N V / (par D).H := div_pos hHV hHp
    have hL : 1 ≤ logScale N := vc_L_ge_one hN
    have hL2 : 0 < 1000 * logScale N ^ 2 := mul_pos (by norm_num) (pow_pos (by linarith) 2)
    have hpos : 0 < V - ‖Sparse.mark ((par D).HV N V) ((n2 : ℝ) * (par D).HV N V) 0 (D.γ 0 j) - c‖ /
        (1000 * logScale N ^ 2) := by
      by_contra hneg
      push_neg at hneg
      nlinarith
    have h3 : ‖Sparse.mark ((par D).HV N V) ((n2 : ℝ) * (par D).HV N V) 0 (D.γ 0 j) - c‖ /
        (1000 * logScale N ^ 2) < V := by linarith
    rw [div_lt_iff₀ hL2] at h3
    have hLV : 0 ≤ logScale N ^ 2 * V := mul_nonneg (sq_nonneg _) hV.le
    have hclose : ‖Sparse.mark ((par D).HV N V) ((n2 : ℝ) * (par D).HV N V) 0 (D.γ 0 j) - c‖ ≤
        10000 * logScale N ^ 2 * V := by
      linarith
    have hMk : Marked D H n t' j := by
      unfold S9.Marked
      refine ⟨cc_cnt H t', hcc_le t' ht't, t', le_rfl, lngB_mark_current D H ⟨ht0, ht't.le.trans htf⟩, V, c, hsz,
        hlat, Or.inr ⟨hR, n2, ht'mem, hcrowd, hclose⟩⟩
    exact hmin t' (ht'u.trans_lt hu) hMk

end ChaosF.Proofs
