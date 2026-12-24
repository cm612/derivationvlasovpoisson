module

public import ChaosF.Section9.LongDefs
public import ChaosF.Section3.Proofs.HistoryLocal

/-! # Part F, Section 9: local invariance of long histories

Append a new group at its entry time. Previous prefixes and their marks agree through
that time, and the stopped impulse agrees there for every label.
-/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries)
open S9 Set Classical

variable {N : ℕ} (D : Block N)

lemma lngA_grp_self (j : Fin N) : j ∈ grp D j := by
  unfold S9.grp
  simp

lemma lngA_mem_grp_symm {i j : Fin N} (h : i ∈ grp D j) : j ∈ grp D i := by
  unfold S9.grp at *
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
  exact h.symm

lemma lngA_mem_grp_trans {i j k : Fin N} (h : i ∈ grp D j) (h' : k ∈ grp D i) : k ∈ grp D j := by
  unfold S9.grp at *
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
  exact h.trans h'

lemma lngA_grp_eq {i j : Fin N} (h : i ∈ grp D j) : grp D i = grp D j := by
  ext k
  exact ⟨lngA_mem_grp_trans D h, lngA_mem_grp_trans D (lngA_mem_grp_symm D h)⟩

lemma lngA_before_closed (H : Entries N) (hO : Closed D D.O) (n : ℕ) : Closed D (before D H n) := by
  intro i hi j hj
  unfold S9.before at hi ⊢
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range] at hi ⊢
  rcases hi with hi | ⟨k, hk, hik⟩
  · exact Or.inl (hO i hi hj)
  · exact Or.inr ⟨k, hk, lngA_mem_grp_trans D hik hj⟩

lemma lngA_grp_before_disjoint (H : Entries N) (hO : Closed D D.O) {n : ℕ} {i j : Fin N}
    (hj : j ∉ before D H n) (hi : i ∈ grp D j) : i ∉ before D H n := by
  intro himem
  exact hj (lngA_before_closed D H hO n i himem (lngA_mem_grp_symm D hi))

lemma lngA_before_ext (H : Entries N) (j : Fin N) (u : ℝ) {n : ℕ} (hn : n ≤ H.len) :
    before D (hiExt H j u) n = before D H n := by
  unfold S9.before
  have h1 : min n (hiExt H j u).len = n := min_eq_left (by rw [hi_len]; omega)
  rw [h1, min_eq_left hn]
  congr 1
  apply Finset.biUnion_congr rfl
  intro i hi
  simp only [Finset.mem_range] at hi
  rw [hi_rep_lt H j u (by omega)]

lemma lngA_cur_ext_lt (H : Entries N) (j : Fin N) (us u : ℝ) (hu : u < us) :
    cur D (hiExt H j us) u = cur D H u := by
  unfold S9.cur
  have hf : (Finset.range (hiExt H j us).len).filter (fun i => (hiExt H j us).time i ≤ u) =
      (Finset.range H.len).filter (fun i => H.time i ≤ u) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, hi_len]
    constructor
    · rintro ⟨h1, h2⟩
      have hne : i ≠ H.len := by
        rintro rfl
        rw [hi_time_last] at h2
        linarith
      refine ⟨by omega, ?_⟩
      rwa [hi_time_lt H j us (by omega)] at h2
    · rintro ⟨h1, h2⟩
      refine ⟨by omega, ?_⟩
      rwa [hi_time_lt H j us h1]
  rw [hf]
  congr 1
  apply Finset.biUnion_congr rfl
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_range] at hi
  rw [hi_rep_lt H j us hi.1]

lemma lngA_cur_eq_before (H : Entries N) (hmono : ∀ i j, i ≤ j → j < H.len → H.time i ≤ H.time j) {u : ℝ}
    (hu : hiLast H ≤ u) : cur D H u = before D H H.len := by
  unfold S9.cur S9.before
  rw [min_self]
  congr 1
  have hf : (Finset.range H.len).filter (fun i => H.time i ≤ u) = Finset.range H.len := by
    apply Finset.filter_true_of_mem
    intro i hi
    simp only [Finset.mem_range] at hi
    exact (hi_time_le_last H hmono hi).trans hu
  rw [hf]

lemma lngA_entry_ext_of_not_mem (H : Entries N) (j : Fin N) (us : ℝ) {i : Fin N} (hi : i ∉ grp D j) :
    entry D (hiExt H j us) i = entry D H i := by
  unfold S9.entry
  by_cases hO : i ∈ D.O
  · simp only [if_pos hO]
  · have hset : ({D.tf + 1} ∪ {t | ∃ k < (hiExt H j us).len,
        i ∈ grp D ((hiExt H j us).rep k) ∧ t = (hiExt H j us).time k}) =
        ({D.tf + 1} ∪ {t | ∃ k < H.len, i ∈ grp D (H.rep k) ∧ t = H.time k}) := by
      ext t
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, hi_len]
      constructor
      · rintro (h | ⟨k, hk, hmem, rfl⟩)
        · exact Or.inl h
        · by_cases hkl : k = H.len
          · subst hkl
            rw [hi_rep_last] at hmem
            exact absurd hmem hi
          · have hk2 : k < H.len := by omega
            rw [hi_rep_lt H j us hk2] at hmem
            exact Or.inr ⟨k, hk2, hmem, by rw [hi_time_lt H j us hk2]⟩
      · rintro (h | ⟨k, hk, hmem, rfl⟩)
        · exact Or.inl h
        · have hk2 : k < H.len + 1 := by omega
          refine Or.inr ⟨k, hk2, ?_, ?_⟩
          · rw [hi_rep_lt H j us hk]; exact hmem
          · rw [hi_time_lt H j us hk]
    simp only [if_neg hO]
    rw [hset]

lemma lngA_grp_rep_mem_before (H : Entries N) {k : ℕ} (hk : k < H.len) {x : Fin N} (hx : x ∈ grp D (H.rep k)) :
    x ∈ before D H H.len := by
  unfold S9.before
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]
  exact Or.inr ⟨k, by simpa using hk, hx⟩

lemma lngA_entry_ext_of_mem (H : Entries N)
    (j : Fin N) (hj : j ∉ before D H H.len) (us : ℝ) (hus : us ≤ D.tf) {i : Fin N}
    (hi : i ∈ grp D j) (hiO : i ∉ D.O) :
    entry D (hiExt H j us) i = us ∧ entry D H i = D.tf + 1 := by
  have hnot : ∀ k < H.len, i ∈ grp D (H.rep k) → False := by
    intro k hk hik
    apply hj
    apply lngA_grp_rep_mem_before D H hk
    exact lngA_mem_grp_trans D hik (lngA_mem_grp_symm D hi)
  unfold S9.entry
  rw [if_neg hiO, if_neg hiO]
  constructor
  · have hset : ({D.tf + 1} ∪ {t | ∃ k < (hiExt H j us).len,
        i ∈ grp D ((hiExt H j us).rep k) ∧ t = (hiExt H j us).time k}) = {D.tf + 1, us} := by
      ext t
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_insert_iff, hi_len]
      constructor
      · rintro (h | ⟨k, hk, hmem, rfl⟩)
        · exact Or.inl h
        · by_cases hkl : k = H.len
          · subst hkl
            rw [hi_time_last]
            exact Or.inr rfl
          · exact absurd hmem (by rw [hi_rep_lt H j us (show k < H.len by omega)]; exact hnot k (by omega))
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr ⟨H.len, by omega, by rw [hi_rep_last]; exact hi, by rw [hi_time_last, h]⟩
    rw [hset]
    apply le_antisymm
    · exact csInf_le (Set.toFinite _).bddBelow (by simp)
    · apply le_csInf ⟨us, by simp⟩
      rintro x (rfl | rfl)
      · linarith
      · exact le_rfl
  · have hempty : {t | ∃ k < H.len, i ∈ grp D (H.rep k) ∧ t = H.time k} = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨k, hk, hmem, _⟩
      exact hnot k hk hmem
    rw [hempty, Set.union_empty, csInf_singleton]

lemma lngA_min_entry_ext (H : Entries N)
    (j : Fin N) (hj : j ∉ before D H H.len) (us : ℝ) (hus : us ≤ D.tf) (v : ℝ) (hv : v ≤ us) (i : Fin N) :
    min v (entry D (hiExt H j us) i) = min v (entry D H i) := by
  by_cases hi : i ∈ grp D j
  · by_cases hiO : i ∈ D.O
    · unfold S9.entry
      simp only [if_pos hiO]
    · obtain ⟨h1, h2⟩ := lngA_entry_ext_of_mem D H j hj us hus hi hiO
      rw [h1, h2, min_eq_left hv, min_eq_left (by linarith : v ≤ D.tf + 1)]
  · rw [lngA_entry_ext_of_not_mem D H j us hi]

lemma lngA_current_ext_of_lt (H : Entries N) (j : Fin N) (us u : ℝ) {n : ℕ} (hn : n < H.len) :
    Current D (hiExt H j us) n u ↔ Current D H n u := by
  have ht : ∀ i < n, (hiExt H j us).time i = H.time i := fun i hi => hi_time_lt H j us (by omega)
  unfold S9.Current
  rw [hi_len]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨by omega, h2, h3, fun i hi => by rw [← ht i hi]; exact h4 i hi,
      fun _ => by rw [← hi_time_lt H j us hn]; exact h5 (by omega)⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨by omega, h2, h3, fun i hi => by rw [ht i hi]; exact h4 i hi,
      fun _ => by rw [hi_time_lt H j us hn]; exact h5 hn⟩

lemma lngA_current_ext_len (H : Entries N) (j : Fin N) (us u : ℝ) (hu : u ≤ us) :
    Current D (hiExt H j us) H.len u ↔ Current D H H.len u := by
  unfold S9.Current
  rw [hi_len]
  constructor
  · rintro ⟨-, h2, h3, h4, -⟩
    exact ⟨le_rfl, h2, h3, fun i hi => by rw [← hi_time_lt H j us hi]; exact h4 i hi,
      fun h => absurd h (lt_irrefl _)⟩
  · rintro ⟨-, h2, h3, h4, -⟩
    exact ⟨by omega, h2, h3, fun i hi => by rw [hi_time_lt H j us hi]; exact h4 i hi,
      fun _ => by rw [hi_time_last]; exact hu⟩

lemma lngA_not_current_ext_succ (H : Entries N) (j : Fin N) (us u : ℝ) (hu : u < us) :
    ¬ Current D (hiExt H j us) (H.len + 1) u := by
  intro h
  unfold S9.Current at h
  have := h.2.2.2.1 H.len (by omega)
  rw [hi_time_last] at this
  linarith

lemma lngA_current_ext (H : Entries N) (j : Fin N) (us u : ℝ) {n : ℕ} (hn : n ≤ H.len) (hu : u ≤ us) :
    Current D (hiExt H j us) n u ↔ Current D H n u := by
  rcases lt_or_eq_of_le hn with h | h
  · exact lngA_current_ext_of_lt D H j us u h
  · subst h
    exact lngA_current_ext_len D H j us u hu

lemma lngA_marked_ext (H : Entries N) (j : Fin N) (us : ℝ) {n : ℕ} (hn : n ≤ H.len) {u : ℝ} (hu : u ≤ us)
    (k : Fin N) : Marked D (hiExt H j us) n u k ↔ Marked D H n u k := by
  have trans : ∀ n' ≤ n, ∀ u' ≤ u, (Current D (hiExt H j us) n' u' ↔ Current D H n' u') :=
    fun n' hn' u' hu' => lngA_current_ext D H j us u' (hn'.trans hn) (hu'.trans hu)
  unfold S9.Marked
  constructor
  · rintro ⟨n', hn', u', hu', hc, V, c, hsz, hlat, hor⟩
    have hn'' : n' ≤ H.len := hn'.trans hn
    rw [lngA_before_ext D H j us hn''] at hor
    exact ⟨n', hn', u', hu', (trans n' hn' u' hu').1 hc, V, c, hsz, hlat, hor⟩
  · rintro ⟨n', hn', u', hu', hc, V, c, hsz, hlat, hor⟩
    have hn'' : n' ≤ H.len := hn'.trans hn
    refine ⟨n', hn', u', hu', (trans n' hn' u' hu').2 hc, V, c, hsz, hlat, ?_⟩
    rw [lngA_before_ext D H j us hn'']
    exact hor

lemma lngA_marked_ext_succ (H : Entries N) (j : Fin N) (us : ℝ) {u : ℝ} (hu : u < us) (k : Fin N) :
    Marked D (hiExt H j us) (H.len + 1) u k ↔ Marked D H H.len u k := by
  unfold S9.Marked
  constructor
  · rintro ⟨n', hn', u', hu', hc, V, c, hsz, hlat, hor⟩
    by_cases hn : n' = H.len + 1
    · subst hn
      exact absurd hc (lngA_not_current_ext_succ D H j us u' (lt_of_le_of_lt hu' hu))
    · have hn2 : n' ≤ H.len := by omega
      rw [lngA_before_ext D H j us hn2] at hor
      exact ⟨n', hn2, u', hu', (lngA_current_ext D H j us u' hn2 (hu'.trans hu.le)).1 hc, V, c, hsz, hlat, hor⟩
  · rintro ⟨n', hn', u', hu', hc, V, c, hsz, hlat, hor⟩
    refine ⟨n', by omega, u', hu', (lngA_current_ext D H j us u' hn' (hu'.trans hu.le)).2 hc, V, c, hsz, hlat, ?_⟩
    rw [lngA_before_ext D H j us hn']
    exact hor

lemma lngA_before_ext_succ (H : Entries N) (j : Fin N) (u : ℝ) :
    before D (hiExt H j u) (H.len + 1) = before D H H.len ∪ grp D j := by
  have hcongr : (Finset.range H.len).biUnion (fun i => grp D ((hiExt H j u).rep i)) =
      (Finset.range H.len).biUnion (fun i => grp D (H.rep i)) :=
    Finset.biUnion_congr rfl (fun i hi => by rw [hi_rep_lt H j u (Finset.mem_range.1 hi)])
  unfold S9.before
  rw [hi_len, min_self, min_self, Finset.range_add_one, Finset.biUnion_insert, hi_rep_last, hcongr]
  ext x
  simp only [Finset.mem_union]
  tauto

lemma lngA_card_step (H : Entries N) (j : Fin N) (u : ℝ) (hj : j ∉ before D H H.len) :
    (before D H H.len).card < (before D (hiExt H j u) (hiExt H j u).len).card := by
  rw [hi_len, lngA_before_ext_succ]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset Finset.subset_union_left]
  exact ⟨j, Finset.mem_union_right _ (lngA_grp_self D j), hj⟩

/-- Before the entry of a label, the stopping time is at least the observation time. -/
lemma lngA_le_entry_of_not_mem_cur (H : Entries N) {v : ℝ} (hv : v ≤ D.tf) {i : Fin N}
    (hi : i ∉ cur D H v) : v ≤ entry D H i := by
  unfold S9.cur at hi
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range] at hi
  have hiO : i ∉ D.O := fun h => hi (Or.inl h)
  unfold S9.entry
  rw [if_neg hiO]
  apply le_csInf ⟨D.tf + 1, Or.inl rfl⟩
  intro t ht
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq] at ht
  rcases ht with rfl | ⟨k, hk, hgrp, rfl⟩
  · linarith
  · exact (lt_of_not_ge fun htime => hi (Or.inr ⟨k, ⟨hk, htime⟩, hgrp⟩)).le

lemma lngA_imp_ext (H : Entries N) (j : Fin N) (hj : j ∉ before D H H.len) (us : ℝ)
    (hus : us ≤ D.tf) (v : ℝ) (hv : v ≤ us) (i : Fin N) :
    imp D (hiExt H j us) v i = imp D H v i := by
  unfold S9.imp
  rw [lngA_min_entry_ext D H j hj us hus v hv i]

lemma lngA_trgRule_ext (H : Entries N) (j : Fin N) (hj : j ∉ before D H H.len) (us : ℝ)
    (hus : us ≤ D.tf) (v : ℝ) (hv : v ≤ us) (i : Fin N) :
    TrgRule D (hiExt H j us) v i ↔ TrgRule D H v i := by
  unfold S9.TrgRule
  rw [lngA_imp_ext D H j hj us hus v hv i]

end ChaosF.Proofs
