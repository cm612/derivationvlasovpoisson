module

public import ChaosF.Section9.Proofs.LngALocal
public import ChaosF.Section9.Proofs.LngAClosed
public import ChaosF.Section3.Proofs.HistoryExists

/-! # Part F, Section 9. First entry and iteration to a complete long history

Adapted from the Section 3 history construction for the long-interval scales and rules. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 MeasureTheory Set Classical
open scoped ENNReal

variable {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}

/-- Completeness strictly before the last entry. -/
def lngA_HEarly (D : Block N) (H : Entries N) : Prop :=
  ∀ u ∈ Icc 0 D.tf, u < hiLast H → ∀ j, j ∉ cur D H u →
    ¬ Marked D H H.len u j ∧ ¬ S9.EncRule D (cur D H u) u j ∧
      ¬ TrgRule D H u j

/-- A partial history: the conditions of `IsHistory` before its last entry. -/
structure lngA_HPartial (D : Block N) (H : Entries N) : Prop where
  mono : ∀ i j, i ≤ j → j < H.len → H.time i ≤ H.time j
  range : ∀ i < H.len, H.time i ∈ Icc 0 D.tf
  new : ∀ i < H.len, H.rep i ∉ before D H i
  cause : ∀ n < H.len, (∃ j ∈ grp D (H.rep n), Marked D H n (H.time n) j) ∨
    ((∀ j, Marked D H n (H.time n) j → j ∈ before D H n) ∧ ∃ j ∈ grp D (H.rep n),
      S9.EncRule D (before D H n) (H.time n) j ∨
        TrgRule D H (H.time n) j)
  early : lngA_HEarly D H

/-- The rule set of the candidate times at label `j`. -/
noncomputable def lngA_HAset (D : Block N) (H : Entries N) (j : Fin N) : Set ℝ :=
  Icc 0 D.tf ∩ {u | Marked D H H.len u j ∨ S9.EncRule D (before D H H.len) u j ∨ TrgRule D H u j}

/-- The candidate times: a rule holds for a group not yet in the current set. -/
noncomputable def lngA_HSset (D : Block N) (H : Entries N) : Set ℝ :=
  Icc (hiLast H) D.tf ∩ ⋃ j ∈ {j : Fin N | j ∉ before D H H.len}, lngA_HAset D H j

lemma lngA_closed_HSset (D : Block N) (hD : Physical D T pad f) (hN : 2 ≤ N)
    (H : Entries N) (hrange : ∀ i < H.len, H.time i ∈ Icc 0 D.tf) : IsClosed (lngA_HSset D H) := by
  have hA : ∀ j : Fin N, IsClosed (lngA_HAset D H j) := by
    intro j
    have e : lngA_HAset D H j =
        ((Icc 0 D.tf ∩ {u | Marked D H H.len u j}) ∪
          (Icc 0 D.tf ∩ {u | S9.EncRule D (before D H H.len) u j})) ∪
        (Icc 0 D.tf ∩ {u | TrgRule D H u j}) := by
      ext u
      simp only [lngA_HAset, mem_inter_iff, mem_union, mem_ofPred_eq]
      tauto
    rw [e]
    exact ((lngA_closed_marked D hD hN H H.len j).union
      (lngA_closed_enc D hD _ j)).union (lngA_closed_trg D hD hN H hrange j)
  have hU : IsClosed (⋃ j ∈ {j : Fin N | j ∉ before D H H.len}, lngA_HAset D H j) :=
    (Set.toFinite _).isClosed_biUnion fun j _ => hA j
  exact isClosed_Icc.inter hU

lemma lngA_partial_ext (D : Block N) (H : Entries N) (hP : lngA_HPartial D H)
    (j : Fin N) (us : ℝ) (hj : j ∉ before D H H.len) (hlo : hiLast H ≤ us) (hus : us ≤ D.tf)
    (hmin : ∀ u, hiLast H ≤ u → u < us → ∀ k, k ∉ before D H H.len →
      ¬ (Marked D H H.len u k ∨ S9.EncRule D (before D H H.len) u k ∨
        TrgRule D H u k))
    (hcause : (∃ k ∈ grp D j, Marked D H H.len us k) ∨
      ((∀ k, Marked D H H.len us k → k ∈ before D H H.len) ∧ ∃ k ∈ grp D j,
        S9.EncRule D (before D H H.len) us k ∨ TrgRule D H us k)) :
    lngA_HPartial D (hiExt H j us) := by
  have hus0 : 0 ≤ us := (hiLast_nonneg D H hP.range).trans hlo
  have hmono := hP.mono
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i k hik hk
    by_cases hkl : k < H.len
    · rw [hi_time_lt H j us (show i < H.len by omega), hi_time_lt H j us hkl]
      exact hP.mono i k hik hkl
    · have hk' : k = H.len := by rw [hi_len] at hk; omega
      subst hk'
      rw [hi_time_last]
      by_cases hil : i < H.len
      · rw [hi_time_lt H j us hil]; exact (hi_time_le_last H hmono hil).trans hlo
      · have : i = H.len := by omega
        subst this; simp [hi_time_last]
  · intro i hi
    by_cases hil : i < H.len
    · rw [hi_time_lt H j us hil]; exact hP.range i hil
    · have : i = H.len := by rw [hi_len] at hi; omega
      subst this; rw [hi_time_last]; exact ⟨hus0, hus⟩
  · intro i hi
    by_cases hil : i < H.len
    · rw [hi_rep_lt H j us hil, lngA_before_ext D H j us (show i ≤ H.len by omega)]; exact hP.new i hil
    · have : i = H.len := by rw [hi_len] at hi; omega
      subst this; rw [hi_rep_last, lngA_before_ext D H j us le_rfl]; exact hj
  · intro n hn
    by_cases hnl : n < H.len
    · have hT : H.time n ≤ us := (hi_time_le_last H hmono hnl).trans hlo
      have hM : ∀ k, Marked D (hiExt H j us) n (H.time n) k ↔ Marked D H n (H.time n) k :=
        fun k => lngA_marked_ext D H j us hnl.le hT k
      have hI : ∀ k, TrgRule D (hiExt H j us) (H.time n) k ↔ TrgRule D H (H.time n) k :=
        fun k => lngA_trgRule_ext D H j hj us hus (H.time n) hT k
      have hB : before D (hiExt H j us) n = before D H n := lngA_before_ext D H j us hnl.le
      rw [hi_rep_lt H j us hnl, hi_time_lt H j us hnl, hB]
      simp only [hM, hI]
      exact hP.cause n hnl
    · have : n = H.len := by rw [hi_len] at hn; omega
      subst this
      rw [hi_rep_last, hi_time_last, lngA_before_ext D H j us le_rfl]
      have hM : ∀ k, Marked D (hiExt H j us) H.len us k ↔ Marked D H H.len us k :=
        fun k => lngA_marked_ext D H j us le_rfl le_rfl k
      have hI : ∀ k, TrgRule D (hiExt H j us) us k ↔ TrgRule D H us k :=
        fun k => lngA_trgRule_ext D H j hj us hus us le_rfl k
      simp only [hM, hI]
      exact hcause
  · intro u hu huLt k hk
    rw [hiLast_hiExt] at huLt
    rw [lngA_cur_ext_lt D H j us u huLt] at hk ⊢
    by_cases hlt : u < hiLast H
    · obtain ⟨h1, h3, h4⟩ := hP.early u hu hlt k hk
      exact ⟨fun h => h1 ((lngA_marked_ext_succ D H j us huLt k).1 h), h3,
        fun h => h4 ((lngA_trgRule_ext D H j hj us hus u huLt.le k).1 h)⟩
    · have hc : cur D H u = before D H H.len := lngA_cur_eq_before D H hmono (not_lt.mp hlt)
      rw [hc] at hk ⊢
      have hn := hmin u (not_lt.mp hlt) huLt k hk
      exact ⟨fun h => hn (Or.inl ((lngA_marked_ext_succ D H j us huLt k).1 h)),
        fun h => hn (Or.inr (Or.inl h)),
        fun h => hn (Or.inr (Or.inr ((lngA_trgRule_ext D H j hj us hus u huLt.le k).1 h)))⟩

/-- One step: the least candidate time `u*` and a group entering there. -/
lemma lngA_hist_step (D : Block N) (hD : Physical D T pad f) (hN : 2 ≤ N)
    (H : Entries N) (hP : lngA_HPartial D H) (hne : (lngA_HSset D H).Nonempty) :
    ∃ j u, j ∉ before D H H.len ∧ lngA_HPartial D (hiExt H j u) ∧
      (before D H H.len).card < (before D (hiExt H j u) (hiExt H j u).len).card := by
  have hrange := hP.range
  have hclosed := lngA_closed_HSset D hD hN H hrange
  have hbdd : BddBelow (lngA_HSset D H) := ⟨hiLast H, fun u hu => hu.1.1⟩
  have hmem : sInf (lngA_HSset D H) ∈ lngA_HSset D H := hclosed.csInf_mem hne hbdd
  have hlo : hiLast H ≤ sInf (lngA_HSset D H) := hmem.1.1
  have hus : sInf (lngA_HSset D H) ≤ D.tf := hmem.1.2
  obtain ⟨j2, hj2, hA2⟩ := Set.mem_iUnion₂.1 hmem.2
  have hmin : ∀ u, hiLast H ≤ u → u < sInf (lngA_HSset D H) → ∀ k, k ∉ before D H H.len →
      ¬ (Marked D H H.len u k ∨ S9.EncRule D (before D H H.len) u k ∨
        TrgRule D H u k) := by
    intro u hu1 hu2 k hk hR
    have hmemu : u ∈ lngA_HSset D H := ⟨⟨hu1, by linarith⟩,
      Set.mem_iUnion₂.2 ⟨k, hk, ⟨⟨(hiLast_nonneg D H hrange).trans hu1, by linarith⟩, hR⟩⟩⟩
    have := csInf_le hbdd hmemu
    linarith
  by_cases hM : ∃ k, k ∉ before D H H.len ∧ Marked D H H.len (sInf (lngA_HSset D H)) k
  · obtain ⟨k, hk, hMk⟩ := hM
    exact ⟨k, sInf (lngA_HSset D H), hk,
      lngA_partial_ext D H hP k _ hk hlo hus hmin (Or.inl ⟨k, lngA_grp_self D k, hMk⟩),
      lngA_card_step D H k _ hk⟩
  · push Not at hM
    have hrule : S9.EncRule D (before D H H.len) (sInf (lngA_HSset D H)) j2 ∨
        TrgRule D H (sInf (lngA_HSset D H)) j2 :=
      hA2.2.resolve_left (fun hMj => hM j2 hj2 hMj)
    refine ⟨j2, sInf (lngA_HSset D H), hj2, lngA_partial_ext D H hP j2 _ hj2 hlo hus hmin
      (Or.inr ⟨fun k hk => ?_, ⟨j2, lngA_grp_self D j2, hrule⟩⟩), lngA_card_step D H j2 _ hj2⟩
    by_contra hkb
    exact hM k hkb hk

/-- A partial history with no rule at any time at or after its last entry is a history. -/
lemma lngA_isHistory_of_partial (D : Block N) (H : Entries N) (hP : lngA_HPartial D H)
    (hnone : ∀ u, hiLast H ≤ u → u ≤ D.tf → ∀ k, k ∉ before D H H.len →
      ¬ (Marked D H H.len u k ∨ S9.EncRule D (before D H H.len) u k ∨
        TrgRule D H u k)) :
    IsHistory D H := by
  refine ⟨hP.mono, hP.range, hP.new, hP.cause, ?_⟩
  intro u hu j hj
  by_cases hlt : u < hiLast H
  · exact hP.early u hu hlt j hj
  · have hc : cur D H u = before D H H.len := lngA_cur_eq_before D H hP.mono (not_lt.mp hlt)
    rw [hc] at hj ⊢
    have hn := hnone u (not_lt.mp hlt) hu.2 j hj
    exact ⟨fun h => hn (Or.inl h), fun h => hn (Or.inr (Or.inl h)),
       fun h => hn (Or.inr (Or.inr h))⟩

lemma lngA_hpartial_empty (D : Block N) (hN : 2 ≤ N) : lngA_HPartial D (emptyEntries N hN) where
  mono := fun _ j _ hj => absurd hj (Nat.not_lt_zero _)
  range := fun _ hi => absurd hi (Nat.not_lt_zero _)
  new := fun _ hi => absurd hi (Nat.not_lt_zero _)
  cause := fun _ hn => absurd hn (Nat.not_lt_zero _)
  early := by
    intro u hu hlt
    rw [hiLast_empty hN] at hlt
    exact absurd (lt_of_le_of_lt hu.1 hlt) (lt_irrefl _)

/-- Iterate the extension step: strong induction on the number of groups still to enter. -/
theorem lngA_exists_aux (D : Block N) (hD : Physical D T pad f) (hN : 2 ≤ N) :
    ∀ m : ℕ, ∀ H : Entries N, lngA_HPartial D H → N ≤ (before D H H.len).card + m →
      ∃ H' : Entries N, IsHistory D H' := by
  intro m
  induction m with
  | zero =>
    intro H hP hcard
    by_cases hne : (lngA_HSset D H).Nonempty
    · exfalso
      obtain ⟨u, hu⟩ := hne
      obtain ⟨j, hj, _⟩ := Set.mem_iUnion₂.1 hu.2
      have hss : before D H H.len ⊂ Finset.univ :=
        (Finset.ssubset_iff_of_subset (Finset.subset_univ _)).2 ⟨j, Finset.mem_univ _, hj⟩
      have hlt := Finset.card_lt_card hss
      simp only [Finset.card_univ, Fintype.card_fin] at hlt
      omega
    · refine ⟨H, lngA_isHistory_of_partial D H hP (fun u hu1 hu2 k hk hR => hne ⟨u, ⟨hu1, hu2⟩,
        Set.mem_iUnion₂.2 ⟨k, hk, ⟨⟨(hiLast_nonneg D H hP.range).trans hu1, hu2⟩, hR⟩⟩⟩)⟩
  | succ m ih =>
    intro H hP hcard
    by_cases hne : (lngA_HSset D H).Nonempty
    · obtain ⟨j, u, _, hP', hlt⟩ := lngA_hist_step D hD hN H hP hne
      exact ih (hiExt H j u) hP' (by omega)
    · refine ⟨H, lngA_isHistory_of_partial D H hP (fun u hu1 hu2 k hk hR => hne ⟨u, ⟨hu1, hu2⟩,
        Set.mem_iUnion₂.2 ⟨k, hk, ⟨⟨(hiLast_nonneg D H hP.range).trans hu1, hu2⟩, hR⟩⟩⟩)⟩

/-- **Existence of a history of entries** (the statement of `ChaosF.S9.exists_long_history`). -/
theorem lngA_exists_history_proof {N : ℕ} (hN : 2 ≤ N) {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N)
    (hD : Physical D T pad f) (_hk : 0 < D.k) :
    ∃ H : Entries N, IsHistory D H :=
  lngA_exists_aux D hD hN N (emptyEntries N hN) (lngA_hpartial_empty D hN) (Nat.le_add_left N _)

end ChaosF.Proofs
