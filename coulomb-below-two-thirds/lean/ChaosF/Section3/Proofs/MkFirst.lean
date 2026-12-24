module

public import ChaosF.Section3.Proofs.HistoryMarked
public import ChaosF.Section3.Proofs.ConcCont
public import ChaosF.Section3.Proofs.MkDataA
public import ChaosF.Section3.Proofs.VisitCounts

/-! # Part F, Section 3: the first marking time of a label (FILE MkFirst, prefix `mf_`)

`mk_first`: if a label `j` is marked on a prefix `(n, t)`, then the set of times `u ∈ [0, t]` at which it is marked is closed
and nonempty, so it has a least element `t_j`; the label is marked at `t_j` and not before. Marking forces `0 ≤ u`, since a
witness has a current set at some time `u' ≤ u`.

`mk_level`: before `t_j` the level of the sparse family with the set `before n` is at most `Wr` at the mark `z_j` of `j`:
an element of the level set above `Wr` is a crowded centre at a time `t' < t_j` whose mark is within the marking radius,
which gives a marking of `j` at `t'`, contradicting minimality.  The witnesses are the current sets `cc_cnt H t'`
(`ConcCont`), for which `before = cur` and `members = cur` by `mk_cur`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical

namespace Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}

/-- A marking time is nonnegative: a witness has a current set at some time `u' ≤ u`, and `Current` forces `0 ≤ u'`. -/
lemma mf_marked_nonneg (D : Block N) (H : Entries N) {n : ℕ} {u : ℝ} {j : Fin N} (hm : H.Marked D n u j) : 0 ≤ u := by
  obtain ⟨n', -, u', hu', hcur, -⟩ := hm
  exact hcur.2.1.trans hu'

/-- **First marking time** (`mk_first`): a label marked at the time `t ∈ [0, tf]` of the prefix is marked at a least time
`t_j ∈ [0, t]`, and not at any earlier time. -/
theorem mk_first (D : Block N) (H : Entries N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (n : ℕ) {t : ℝ}
    (ht0 : 0 ≤ t) (htf : t ≤ D.tf) (j : Fin N) (hm : H.Marked D n t j) :
    ∃ tj ∈ Icc 0 t, H.Marked D n tj j ∧ ∀ u < tj, ¬ H.Marked D n u j := by
  set K : Set ℝ := Icc 0 t ∩ {u | H.Marked D n u j} with hKdef
  have hK' : K = (Icc 0 D.tf ∩ {u | H.Marked D n u j}) ∩ Icc 0 t := by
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
    exact (closed_marked D hD hN H n j).inter isClosed_Icc
  have hcpt : IsCompact K := isCompact_Icc.of_isClosed_subset hcl inter_subset_left
  have hne : K.Nonempty := ⟨t, ⟨⟨ht0, le_rfl⟩, hm⟩⟩
  have hmem : sInf K ∈ K := hcpt.sInf_mem hne
  obtain ⟨hI, hMk⟩ := hmem
  refine ⟨sInf K, hI, hMk, fun u hu hmk => ?_⟩
  have hu0 : 0 ≤ u := mf_marked_nonneg D H hmk
  have hut : u ≤ t := hu.le.trans hI.2
  have hmemu : u ∈ K := ⟨⟨hu0, hut⟩, hmk⟩
  have hle : sInf K ≤ u := csInf_le hcpt.bddBelow hmemu
  linarith

section Level

variable (D : Block N) (H : Entries N)

/-- The current set at a time is the set of the groups entered before the count `cc_cnt`. -/
lemma mf_cur_eq_before (hH : H.IsHistory D) {t' : ℝ} (ht' : t' ∈ Icc 0 D.tf) :
    H.cur D t' = H.before D (cc_cnt H t') := by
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
  unfold Entries.cur Entries.before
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

/-- The mark of `x` at the slab `[a, a + H_V]` is the transported mark at the level `H`. -/
lemma mf_mark_eq (Hh HV a : ℝ) (hH : Hh ≠ 0) (x : Phase) :
    Sparse.mark HV a 0 x = ((HV⁻¹) • (Hh • (Sparse.mark Hh 0 0 x).1 + a • (Sparse.mark Hh 0 0 x).2),
      (Sparse.mark Hh 0 0 x).2) := by
  unfold Sparse.mark
  simp [zero_sub, neg_smul, sub_neg_eq_add, smul_inv_smul₀ hH]

end Level

/-- **Level before the first marking** (`mk_level`): for `u < t_j` the level of the sparse family with the set `before n`
is at most `Wr` at the mark `z_j = mark H 0 0 (γ 0 j)`. -/
theorem mk_level (D : Block N) (H : Entries N) (hH : H.IsHistory D) (hD : D.Physical T pad f) (hN : 2 ≤ N)
    {n : ℕ} {t : ℝ} (hc : H.Current D n t) (j : Fin N) {tj : ℝ} (htj : tj ≤ t)
    (hmin : ∀ u < tj, ¬ H.Marked D n u j) (u : ℝ) (hu : u < tj) :
    Sparse.level D.par (H.before D n) (H.entry D) D.γ u (Sparse.mark D.par.H 0 0 (D.γ 0 j)) ≤ D.par.Wr := by
  have hWr : 0 < D.par.Wr := par_Wr_pos D hN
  have hHp : 0 < D.par.H := par_H_pos D hN
  have htf : t ≤ D.tf := hc.2.2.1
  have hm : ∀ t' : ℝ, 0 ≤ t' → t' < t →
      Sparse.members (H.before D n) (H.entry D) t' = H.before D (cc_cnt H t') := fun t' h0 h1 =>
    (mk_cur D H hH hc h0 h1 htf).trans (mf_cur_eq_before D H hH ⟨h0, h1.le.trans htf⟩)
  have hcc_le : ∀ t' : ℝ, t' < t → cc_cnt H t' ≤ n := fun t' h1 =>
    cc_cnt_le_of H t' n hc.1 (fun hlt => h1.trans_le (hc.2.2.2.2 hlt))
  have hHne : D.par.H ≠ 0 := hHp.ne'
  have hu_t : u < t := hu.trans_le htj
  unfold Sparse.level
  apply csSup_le ⟨D.par.Wr, Or.inl (Or.inl (Set.mem_singleton _))⟩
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
    have hd : 0 ≤ ‖Sparse.mark D.par.H 0 0 (D.γ 0 j) - c‖ := norm_nonneg _
    have hclose : ‖Sparse.mark D.par.H 0 0 (D.γ 0 j) - c‖ ≤ 10000 * V := by
      have h1 : ‖Sparse.mark D.par.H 0 0 (D.γ 0 j) - c‖ / 1000 < V := by linarith
      rw [div_lt_iff₀ (by norm_num)] at h1
      linarith
    rw [hm t' ht0 ht't] at hcrowd
    have hMk : H.Marked D n t' j := by
      unfold Entries.Marked
      refine ⟨cc_cnt H t', hcc_le t' ht't, t', le_rfl, cc_current_cnt D H hH ⟨ht0, ht't.le.trans htf⟩, V, c, hsz,
        hlat, Or.inl ⟨hR1, hcrowd, hclose⟩⟩
    exact hmin t' (ht'u.trans_lt hu) hMk
  · -- second family
    obtain ⟨hsz, hR, hlat, ⟨n2, rfl⟩, t', ht'mem, ht'u, hcrowd⟩ := hcr
    have hHV : 0 < D.par.HV N V := by
      have hV : 0 < V := by
        obtain ⟨l, hl, -⟩ := hsz
        rw [hl]
        exact mul_pos (pow_pos two_pos l) hWr
      exact par_HV_pos D hN hV
    have hV : 0 < V := by
      obtain ⟨l, hl, -⟩ := hsz
      rw [hl]
      exact mul_pos (pow_pos two_pos l) hWr
    have ha0 : 0 ≤ (n2 : ℝ) * D.par.HV N V := mul_nonneg (Nat.cast_nonneg _) hHV.le
    have ht0 : 0 ≤ t' := ha0.trans ht'mem.1
    have ht't : t' < t := ht'u.trans_lt hu_t
    rw [hm t' ht0 ht't] at hcrowd
    have hmk2 := mf_mark_eq D.par.H (D.par.HV N V) ((n2 : ℝ) * D.par.HV N V) hHne (D.γ 0 j)
    rw [← hmk2] at hgt
    have hq : 0 < D.par.HV N V / D.par.H := div_pos hHV hHp
    have hL : 1 ≤ logScale N := vc_L_ge_one hN
    have hL2 : 0 < 1000 * logScale N ^ 2 := mul_pos (by norm_num) (pow_pos (by linarith) 2)
    have hpos : 0 < V - ‖Sparse.mark (D.par.HV N V) ((n2 : ℝ) * D.par.HV N V) 0 (D.γ 0 j) - c‖ /
        (1000 * logScale N ^ 2) := by
      by_contra hneg
      push_neg at hneg
      nlinarith
    have h3 : ‖Sparse.mark (D.par.HV N V) ((n2 : ℝ) * D.par.HV N V) 0 (D.γ 0 j) - c‖ /
        (1000 * logScale N ^ 2) < V := by linarith
    rw [div_lt_iff₀ hL2] at h3
    have hLV : 0 ≤ logScale N ^ 2 * V := mul_nonneg (sq_nonneg _) hV.le
    have hclose : ‖Sparse.mark (D.par.HV N V) ((n2 : ℝ) * D.par.HV N V) 0 (D.γ 0 j) - c‖ ≤
        10000 * logScale N ^ 2 * V := by
      linarith
    have hMk : H.Marked D n t' j := by
      unfold Entries.Marked
      refine ⟨cc_cnt H t', hcc_le t' ht't, t', le_rfl, cc_current_cnt D H hH ⟨ht0, ht't.le.trans htf⟩, V, c, hsz,
        hlat, Or.inr ⟨hR, n2, ht'mem, hcrowd, hclose⟩⟩
    exact hmin t' (ht'u.trans_lt hu) hMk

end Proofs

end ChaosF
