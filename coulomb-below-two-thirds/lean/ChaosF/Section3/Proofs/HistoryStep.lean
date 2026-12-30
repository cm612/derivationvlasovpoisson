module

public import ChaosF.Gen.Defs
public import ChaosF.Section3.Proofs.HistoryMarked

/-! # Part F, Section 3: one extension step of a history (FILE 4 of the history proof)

A partial history satisfies the conditions of `IsHistory` before its last entry. If some group is not yet
in the current set and a rule holds at some time at or after the last entry, the least such time `u*` is attained
(the candidate set is closed), and the extension at `u*` by a suitable group is again a partial history with a
larger set `before`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}

/-- Completeness strictly before the last entry. -/
def HEarly (D : Block N) (H : Entries N) : Prop :=
  ∀ u ∈ Icc 0 D.tf, u < hiLast H → ∀ j, j ∉ H.cur D u →
    ¬ H.Marked D H.len u j ∧ ¬ Entries.VelRule D u j ∧ ¬ Entries.EncRule D (H.cur D u) u j ∧
      ¬ H.ImpRule D u j

/-- A partial history: the conditions of `IsHistory` before its last entry. -/
structure HPartial (D : Block N) (H : Entries N) : Prop where
  mono : ∀ i j, i ≤ j → j < H.len → H.time i ≤ H.time j
  range : ∀ i < H.len, H.time i ∈ Icc 0 D.tf
  new : ∀ i < H.len, H.rep i ∉ H.before D i
  cause : ∀ n < H.len, (∃ j ∈ D.grp (H.rep n), H.Marked D n (H.time n) j) ∨
    ((∀ j, H.Marked D n (H.time n) j → j ∈ H.before D n) ∧ ∃ j ∈ D.grp (H.rep n),
      Entries.VelRule D (H.time n) j ∨ Entries.EncRule D (H.before D n) (H.time n) j ∨
        H.ImpRule D (H.time n) j)
  early : HEarly D H

lemma hiLast_nonneg (D : Block N) (H : Entries N) (hr : ∀ i < H.len, H.time i ∈ Icc 0 D.tf) :
    0 ≤ hiLast H := by
  unfold hiLast
  split_ifs with h0
  · exact le_refl 0
  · exact (hr _ (by omega)).1

lemma hiLast_hiExt (H : Entries N) (j : Fin N) (u : ℝ) : hiLast (hiExt H j u) = u := by
  unfold hiLast
  rw [if_neg (by rw [hi_len]; omega)]
  rw [hi_len, Nat.add_sub_cancel]
  exact hi_time_last H j u

lemma hi_before_succ (D : Block N) (H : Entries N) (j : Fin N) (u : ℝ) :
    (hiExt H j u).before D (H.len + 1) = H.before D H.len ∪ D.grp j := by
  have hcongr : (Finset.range H.len).biUnion (fun i => D.grp ((hiExt H j u).rep i)) =
      (Finset.range H.len).biUnion (fun i => D.grp (H.rep i)) :=
    Finset.biUnion_congr rfl (fun i hi => by rw [hi_rep_lt H j u (Finset.mem_range.1 hi)])
  unfold Entries.before
  rw [hi_len, min_self, min_self, Finset.range_add_one, Finset.biUnion_insert, hi_rep_last, hcongr]
  ext x
  simp only [Finset.mem_union]
  tauto

lemma card_step (D : Block N) (H : Entries N) (j : Fin N) (u : ℝ) (hj : j ∉ H.before D H.len) :
    (H.before D H.len).card < ((hiExt H j u).before D (hiExt H j u).len).card := by
  rw [hi_len, hi_before_succ]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset Finset.subset_union_left]
  exact ⟨j, Finset.mem_union_right _ (grp_self D j), hj⟩

/-- The rule set of the candidate times at label `j`. -/
noncomputable def HAset (D : Block N) (H : Entries N) (j : Fin N) : Set ℝ :=
  Icc 0 D.tf ∩ {u | H.Marked D H.len u j ∨ Entries.VelRule D u j ∨
    Entries.EncRule D (H.before D H.len) u j ∨ H.ImpRule D u j}

/-- The candidate times: a rule holds for a group not yet in the current set. -/
noncomputable def HSset (D : Block N) (H : Entries N) : Set ℝ :=
  Icc (hiLast H) D.tf ∩ ⋃ j ∈ {j : Fin N | j ∉ H.before D H.len}, HAset D H j

lemma closed_HSset (D : Block N) (hD : D.Physical T pad f) (hpad : D.tf < pad) (hN : 2 ≤ N)
    (H : Entries N) (hrange : ∀ i < H.len, H.time i ∈ Icc 0 D.tf) : IsClosed (HSset D H) := by
  have hA : ∀ j : Fin N, IsClosed (HAset D H j) := by
    intro j
    have e : HAset D H j =
        (((Icc 0 D.tf ∩ {u | H.Marked D H.len u j}) ∪ (Icc 0 D.tf ∩ {u | Entries.VelRule D u j})) ∪
          (Icc 0 D.tf ∩ {u | Entries.EncRule D (H.before D H.len) u j})) ∪
        (Icc 0 D.tf ∩ {u | H.ImpRule D u j}) := by
      ext u
      simp only [HAset, mem_inter_iff, mem_union, mem_setOf_eq]
      tauto
    rw [e]
    exact (((closed_marked D hD hN H H.len j).union (closed_vel D hD hpad j)).union
      (closed_enc D hD hN _ j)).union (closed_imp D hD hN H hrange j)
  have hU : IsClosed (⋃ j ∈ {j : Fin N | j ∉ H.before D H.len}, HAset D H j) :=
    (Set.toFinite _).isClosed_biUnion fun j _ => hA j
  exact isClosed_Icc.inter hU

lemma partial_ext (D : Block N) (hD : D.Physical T pad f) (H : Entries N) (hP : HPartial D H)
    (j : Fin N) (us : ℝ) (hj : j ∉ H.before D H.len) (hlo : hiLast H ≤ us) (hus : us ≤ D.tf)
    (hmin : ∀ u, hiLast H ≤ u → u < us → ∀ k, k ∉ H.before D H.len →
      ¬ (H.Marked D H.len u k ∨ Entries.VelRule D u k ∨ Entries.EncRule D (H.before D H.len) u k ∨
        H.ImpRule D u k))
    (hcause : (∃ k ∈ D.grp j, H.Marked D H.len us k) ∨
      ((∀ k, H.Marked D H.len us k → k ∈ H.before D H.len) ∧ ∃ k ∈ D.grp j,
        Entries.VelRule D us k ∨ Entries.EncRule D (H.before D H.len) us k ∨ H.ImpRule D us k)) :
    HPartial D (hiExt H j us) := by
  have hO : GroupClosed D.φ D.t₀ (D.γ 0) D.O := hD.omitted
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
    · rw [hi_rep_lt H j us hil, hi_before D H j us (show i ≤ H.len by omega)]; exact hP.new i hil
    · have : i = H.len := by rw [hi_len] at hi; omega
      subst this; rw [hi_rep_last, hi_before D H j us le_rfl]; exact hj
  · intro n hn
    by_cases hnl : n < H.len
    · have hT : H.time n ≤ us := (hi_time_le_last H hmono hnl).trans hlo
      have hM : ∀ k, (hiExt H j us).Marked D n (H.time n) k ↔ H.Marked D n (H.time n) k :=
        fun k => hi_marked_le D H j us hnl.le hT k
      have hI : ∀ k, (hiExt H j us).ImpRule D (H.time n) k ↔ H.ImpRule D (H.time n) k :=
        fun k => hi_imp D H hO j hj us hus hus0 (H.time n) hT k
      have hB : (hiExt H j us).before D n = H.before D n := hi_before D H j us hnl.le
      rw [hi_rep_lt H j us hnl, hi_time_lt H j us hnl, hB]
      simp only [hM, hI]
      exact hP.cause n hnl
    · have : n = H.len := by rw [hi_len] at hn; omega
      subst this
      rw [hi_rep_last, hi_time_last, hi_before D H j us le_rfl]
      have hM : ∀ k, (hiExt H j us).Marked D H.len us k ↔ H.Marked D H.len us k :=
        fun k => hi_marked_le D H j us le_rfl le_rfl k
      have hI : ∀ k, (hiExt H j us).ImpRule D us k ↔ H.ImpRule D us k :=
        fun k => hi_imp D H hO j hj us hus hus0 us le_rfl k
      simp only [hM, hI]
      exact hcause
  · intro u hu huLt k hk
    rw [hiLast_hiExt] at huLt
    rw [hi_cur_lt D H j us u huLt] at hk ⊢
    by_cases hlt : u < hiLast H
    · obtain ⟨h1, h2, h3, h4⟩ := hP.early u hu hlt k hk
      exact ⟨fun h => h1 ((hi_marked_succ D H j us huLt k).1 h), h2, h3,
        fun h => h4 ((hi_imp D H hO j hj us hus hus0 u huLt.le k).1 h)⟩
    · have hc : H.cur D u = H.before D H.len := hi_cur_last D H hmono (not_lt.mp hlt)
      rw [hc] at hk ⊢
      have hn := hmin u (not_lt.mp hlt) huLt k hk
      exact ⟨fun h => hn (Or.inl ((hi_marked_succ D H j us huLt k).1 h)),
        fun h => hn (Or.inr (Or.inl h)), fun h => hn (Or.inr (Or.inr (Or.inl h))),
        fun h => hn (Or.inr (Or.inr (Or.inr ((hi_imp D H hO j hj us hus hus0 u huLt.le k).1 h))))⟩

/-- One step: the least candidate time `u*` and a group entering there. -/
lemma hist_step (D : Block N) (hD : D.Physical T pad f) (hpad : D.tf < pad) (hN : 2 ≤ N)
    (H : Entries N) (hP : HPartial D H) (hne : (HSset D H).Nonempty) :
    ∃ j u, j ∉ H.before D H.len ∧ HPartial D (hiExt H j u) ∧
      (H.before D H.len).card < ((hiExt H j u).before D (hiExt H j u).len).card := by
  have hrange := hP.range
  have hclosed := closed_HSset D hD hpad hN H hrange
  have hbdd : BddBelow (HSset D H) := ⟨hiLast H, fun u hu => hu.1.1⟩
  have hmem : sInf (HSset D H) ∈ HSset D H := hclosed.csInf_mem hne hbdd
  have hlo : hiLast H ≤ sInf (HSset D H) := hmem.1.1
  have hus : sInf (HSset D H) ≤ D.tf := hmem.1.2
  obtain ⟨j2, hj2, hA2⟩ := Set.mem_iUnion₂.1 hmem.2
  have hmin : ∀ u, hiLast H ≤ u → u < sInf (HSset D H) → ∀ k, k ∉ H.before D H.len →
      ¬ (H.Marked D H.len u k ∨ Entries.VelRule D u k ∨ Entries.EncRule D (H.before D H.len) u k ∨
        H.ImpRule D u k) := by
    intro u hu1 hu2 k hk hR
    have hmemu : u ∈ HSset D H := ⟨⟨hu1, by linarith⟩,
      Set.mem_iUnion₂.2 ⟨k, hk, ⟨⟨(hiLast_nonneg D H hrange).trans hu1, by linarith⟩, hR⟩⟩⟩
    have := csInf_le hbdd hmemu
    linarith
  by_cases hM : ∃ k, k ∉ H.before D H.len ∧ H.Marked D H.len (sInf (HSset D H)) k
  · obtain ⟨k, hk, hMk⟩ := hM
    exact ⟨k, sInf (HSset D H), hk,
      partial_ext D hD H hP k _ hk hlo hus hmin (Or.inl ⟨k, grp_self D k, hMk⟩),
      card_step D H k _ hk⟩
  · push_neg at hM
    have hrule : Entries.VelRule D (sInf (HSset D H)) j2 ∨
        Entries.EncRule D (H.before D H.len) (sInf (HSset D H)) j2 ∨
        H.ImpRule D (sInf (HSset D H)) j2 :=
      hA2.2.resolve_left (fun hMj => hM j2 hj2 hMj)
    refine ⟨j2, sInf (HSset D H), hj2, partial_ext D hD H hP j2 _ hj2 hlo hus hmin
      (Or.inr ⟨fun k hk => ?_, ⟨j2, grp_self D j2, hrule⟩⟩), card_step D H j2 _ hj2⟩
    by_contra hkb
    exact hM k hkb hk

/-- A partial history with no rule at any time at or after its last entry is a history. -/
lemma isHistory_of_partial (D : Block N) (H : Entries N) (hP : HPartial D H)
    (hnone : ∀ u, hiLast H ≤ u → u ≤ D.tf → ∀ k, k ∉ H.before D H.len →
      ¬ (H.Marked D H.len u k ∨ Entries.VelRule D u k ∨ Entries.EncRule D (H.before D H.len) u k ∨
        H.ImpRule D u k)) :
    H.IsHistory D := by
  refine ⟨hP.mono, hP.range, hP.new, hP.cause, ?_⟩
  intro u hu j hj
  by_cases hlt : u < hiLast H
  · exact hP.early u hu hlt j hj
  · have hc : H.cur D u = H.before D H.len := hi_cur_last D H hP.mono (not_lt.mp hlt)
    rw [hc] at hj ⊢
    have hn := hnone u (not_lt.mp hlt) hu.2 j hj
    exact ⟨fun h => hn (Or.inl h), fun h => hn (Or.inr (Or.inl h)),
      fun h => hn (Or.inr (Or.inr (Or.inl h))), fun h => hn (Or.inr (Or.inr (Or.inr h)))⟩

end ChaosF.Proofs
