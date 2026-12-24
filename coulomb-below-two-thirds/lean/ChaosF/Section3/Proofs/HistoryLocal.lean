module

public import ChaosF.Section3.RegularDefs

/-! # Part F, Section 3: local invariance of a history under one extension (FILE 1 of the history proof)

`hiExt H j u` appends the entry of the group of `j` at the time `u`.  For `u* ≥ lastT H` with `j ∉ before H.len`, the
partial history `H` and its extension agree (before `u*`) on the current sets, the entry times up to `u*`, the integrals
`A`, `𝒜`, `C`, the impulse rule, and the marks. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical
open scoped ENNReal

variable {N : ℕ}

/-- Append the entry of the group of `j` at the time `u`. -/
def hiExt (H : Entries N) (j : Fin N) (u : ℝ) : Entries N :=
  ⟨H.len + 1, fun n => if n = H.len then j else H.rep n, fun n => if n = H.len then u else H.time n⟩

/-- The time of the last entry (`0` for the empty history). -/
noncomputable def hiLast (H : Entries N) : ℝ := if H.len = 0 then 0 else H.time (H.len - 1)

lemma hi_len (H : Entries N) (j : Fin N) (u : ℝ) : (hiExt H j u).len = H.len + 1 := rfl

lemma hi_rep_last (H : Entries N) (j : Fin N) (u : ℝ) : (hiExt H j u).rep H.len = j := by
  simp [hiExt]

lemma hi_time_last (H : Entries N) (j : Fin N) (u : ℝ) : (hiExt H j u).time H.len = u := by
  simp [hiExt]

lemma hi_rep_lt (H : Entries N) (j : Fin N) (u : ℝ) {i : ℕ} (hi : i < H.len) : (hiExt H j u).rep i = H.rep i := by
  simp [hiExt, show i ≠ H.len by omega]

lemma hi_time_lt (H : Entries N) (j : Fin N) (u : ℝ) {i : ℕ} (hi : i < H.len) : (hiExt H j u).time i = H.time i := by
  simp [hiExt, show i ≠ H.len by omega]

/-! ### Groups -/

section Groups
variable (D : Block N)

lemma grp_self (j : Fin N) : j ∈ D.grp j := by
  unfold Block.grp group
  simp [SimpleGraph.Reachable.refl]

lemma mem_grp_symm {i j : Fin N} (h : i ∈ D.grp j) : j ∈ D.grp i := by
  unfold Block.grp group at *
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
  exact h.symm

lemma mem_grp_trans {i j k : Fin N} (h : i ∈ D.grp j) (h' : k ∈ D.grp i) : k ∈ D.grp j := by
  unfold Block.grp group at *
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
  exact h.trans h'

lemma grp_before_disj (H : Entries N) (hO : GroupClosed D.φ D.t₀ (D.γ 0) D.O) {j i : Fin N}
    (hj : j ∉ H.before D H.len) (hi : i ∈ D.grp j) : i ∉ H.before D H.len := by
  intro h
  apply hj
  unfold Entries.before at h ⊢
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range] at h ⊢
  rcases h with h | ⟨k, hk, hik⟩
  · exact Or.inl (hO i h (mem_grp_symm D hi))
  · right
    refine ⟨k, by simpa using hk, ?_⟩
    simp at hk
    exact mem_grp_trans D hik (mem_grp_symm D hi)

end Groups

/-! ### Before, current sets -/

section Cur
variable (D : Block N)

lemma hi_before (H : Entries N) (j : Fin N) (u : ℝ) {n : ℕ} (hn : n ≤ H.len) :
    (hiExt H j u).before D n = H.before D n := by
  unfold Entries.before
  have h1 : min n (hiExt H j u).len = n := min_eq_left (by rw [hi_len]; omega)
  rw [h1, min_eq_left hn]
  congr 1
  apply Finset.biUnion_congr rfl
  intro i hi
  simp only [Finset.mem_range] at hi
  rw [hi_rep_lt H j u (by omega)]

lemma hi_cur_lt (H : Entries N) (j : Fin N) (us u : ℝ) (hu : u < us) :
    (hiExt H j us).cur D u = H.cur D u := by
  unfold Entries.cur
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

/-- The time of every entry is at most `hiLast H` (monotone history). -/
lemma hi_time_le_last (H : Entries N) (hmono : ∀ i j, i ≤ j → j < H.len → H.time i ≤ H.time j)
    {i : ℕ} (hi : i < H.len) : H.time i ≤ hiLast H := by
  unfold hiLast
  split_ifs with h0
  · omega
  · exact hmono i (H.len - 1) (by omega) (by omega)

lemma hi_cur_last (H : Entries N) (hmono : ∀ i j, i ≤ j → j < H.len → H.time i ≤ H.time j) {u : ℝ}
    (hu : hiLast H ≤ u) : H.cur D u = H.before D H.len := by
  unfold Entries.cur Entries.before
  rw [min_self]
  congr 1
  have hf : (Finset.range H.len).filter (fun i => H.time i ≤ u) = Finset.range H.len := by
    apply Finset.filter_true_of_mem
    intro i hi
    simp only [Finset.mem_range] at hi
    exact (hi_time_le_last H hmono hi).trans hu
  rw [hf]

end Cur


/-! ### Entry times -/

section Entry
variable (D : Block N)

lemma hi_entry_not (H : Entries N) (j : Fin N) (us : ℝ) {i : Fin N} (hi : i ∉ D.grp j) :
    (hiExt H j us).entry D i = H.entry D i := by
  unfold Entries.entry
  by_cases hO : i ∈ D.O
  · simp only [if_pos hO]
  · have hset : ({D.tf + 1} ∪ {t | ∃ k < (hiExt H j us).len,
        i ∈ D.grp ((hiExt H j us).rep k) ∧ t = (hiExt H j us).time k}) =
        ({D.tf + 1} ∪ {t | ∃ k < H.len, i ∈ D.grp (H.rep k) ∧ t = H.time k}) := by
      ext t
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_setOf_eq, hi_len]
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

lemma grp_rep_sub_before (H : Entries N) {k : ℕ} (hk : k < H.len) {x : Fin N} (hx : x ∈ D.grp (H.rep k)) :
    x ∈ H.before D H.len := by
  unfold Entries.before
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]
  exact Or.inr ⟨k, by simpa using hk, hx⟩

lemma hi_entry_mem (H : Entries N) (hO : GroupClosed D.φ D.t₀ (D.γ 0) D.O)
    (j : Fin N) (hj : j ∉ H.before D H.len) (us : ℝ) (hus : us ≤ D.tf) {i : Fin N}
    (hi : i ∈ D.grp j) (hiO : i ∉ D.O) :
    (hiExt H j us).entry D i = us ∧ H.entry D i = D.tf + 1 := by
  have hnot : ∀ k < H.len, i ∈ D.grp (H.rep k) → False := by
    intro k hk hik
    apply hj
    apply grp_rep_sub_before D H hk
    exact mem_grp_trans D hik (mem_grp_symm D hi)
  unfold Entries.entry
  rw [if_neg hiO, if_neg hiO]
  constructor
  · have hset : ({D.tf + 1} ∪ {t | ∃ k < (hiExt H j us).len,
        i ∈ D.grp ((hiExt H j us).rep k) ∧ t = (hiExt H j us).time k}) = {D.tf + 1, us} := by
      ext t
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_setOf_eq, Set.mem_insert_iff, hi_len]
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
  · have hempty : {t | ∃ k < H.len, i ∈ D.grp (H.rep k) ∧ t = H.time k} = ∅ := by
      ext t
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨k, hk, hmem, _⟩
      exact hnot k hk hmem
    rw [hempty, Set.union_empty, csInf_singleton]

lemma hi_entry_min (H : Entries N) (hO : GroupClosed D.φ D.t₀ (D.γ 0) D.O)
    (j : Fin N) (hj : j ∉ H.before D H.len) (us : ℝ) (hus : us ≤ D.tf) (v : ℝ) (hv : v ≤ us) (i : Fin N) :
    min v ((hiExt H j us).entry D i) = min v (H.entry D i) := by
  by_cases hi : i ∈ D.grp j
  · by_cases hiO : i ∈ D.O
    · unfold Entries.entry
      simp only [if_pos hiO]
    · obtain ⟨h1, h2⟩ := hi_entry_mem D H hO j hj us hus hi hiO
      rw [h1, h2, min_eq_left hv, min_eq_left (by linarith : v ≤ D.tf + 1)]
  · rw [hi_entry_not D H j us hi]

end Entry

/-! ### Integrals -/

lemma int_congr_below {g g' : ℝ → ℝ} {m c : ℝ} (hm : m ≤ c) (h0 : 0 ≤ c)
    (hg : ∀ x, x < c → g x = g' x) :
    ∫ x in (0 : ℝ)..m, g x = ∫ x in (0 : ℝ)..m, g' x := by
  apply intervalIntegral.integral_congr_ae
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ c := by
    rw [ae_iff]; simp
  filter_upwards [hae] with x hx hxI
  apply hg
  have h2 : x ≤ c := le_trans hxI.2 (max_le h0 hm)
  exact lt_of_le_of_ne h2 hx


/-! ### The integrals, the maxima, the impulse rule -/

section Rules
variable (D : Block N)

lemma hi_A (H : Entries N) (hO : GroupClosed D.φ D.t₀ (D.γ 0) D.O) (j : Fin N)
    (hj : j ∉ H.before D H.len) (us : ℝ) (hus : us ≤ D.tf) (hus0 : 0 ≤ us) (v : ℝ) (hv : v ≤ us)
    (i : Fin N) : (hiExt H j us).A D v i = H.A D v i := by
  unfold Entries.A
  rw [hi_entry_min D H hO j hj us hus v hv i]
  apply int_congr_below ((min_le_left _ _).trans hv) hus0
  intro x hx
  rw [hi_cur_lt D H j us x hx]

lemma hi_Amax (H : Entries N) (hO : GroupClosed D.φ D.t₀ (D.γ 0) D.O) (j : Fin N)
    (hj : j ∉ H.before D H.len) (us : ℝ) (hus : us ≤ D.tf) (hus0 : 0 ≤ us) (v : ℝ) (hv : v ≤ us)
    (k : Fin N) : (hiExt H j us).Amax D v k = H.Amax D v k := by
  unfold Entries.Amax
  simp only [hi_A D H hO j hj us hus hus0 v hv]

lemma hi_displaced (H : Entries N) (hO : GroupClosed D.φ D.t₀ (D.γ 0) D.O) (j : Fin N)
    (hj : j ∉ H.before D H.len) (us : ℝ) (hus : us ≤ D.tf) (hus0 : 0 ≤ us) (u : ℝ) (hu : u < us)
    (i : Fin N) : (hiExt H j us).Displaced D u i ↔ H.Displaced D u i := by
  unfold Entries.Displaced
  rw [hi_cur_lt D H j us u hu, hi_Amax D H hO j hj us hus hus0 u hu.le i]

lemma hi_Cimp (H : Entries N) (hO : GroupClosed D.φ D.t₀ (D.γ 0) D.O) (j : Fin N)
    (hj : j ∉ H.before D H.len) (us : ℝ) (hus : us ≤ D.tf) (hus0 : 0 ≤ us) (v : ℝ) (hv : v ≤ us)
    (k : Fin N) : (hiExt H j us).Cimp D v k = H.Cimp D v k := by
  unfold Entries.Cimp
  rw [hi_entry_min D H hO j hj us hus v hv k]
  apply int_congr_below ((min_le_left _ _).trans hv) hus0
  intro x hx
  have hp : ∀ i, ((hiExt H j us).Displaced D x i ∧ i ∉ D.grp k ∧ D.r x i k ≤ sc eb N) ↔
      (H.Displaced D x i ∧ i ∉ D.grp k ∧ D.r x i k ≤ sc eb N) := fun i => by
    rw [hi_displaced D H hO j hj us hus hus0 x hx i]
  simp only [hp]

lemma hi_imp (H : Entries N) (hO : GroupClosed D.φ D.t₀ (D.γ 0) D.O) (j : Fin N)
    (hj : j ∉ H.before D H.len) (us : ℝ) (hus : us ≤ D.tf) (hus0 : 0 ≤ us) (v : ℝ) (hv : v ≤ us)
    (k : Fin N) : (hiExt H j us).ImpRule D v k ↔ H.ImpRule D v k := by
  unfold Entries.ImpRule
  rw [hi_Amax D H hO j hj us hus hus0 v hv k, hi_Cimp D H hO j hj us hus hus0 v hv k]

/-! ### Current sets and marks -/

lemma hi_current_lt (H : Entries N) (j : Fin N) (us u : ℝ) {n : ℕ} (hn : n < H.len) :
    (hiExt H j us).Current D n u ↔ H.Current D n u := by
  have ht : ∀ i < n, (hiExt H j us).time i = H.time i := fun i hi => hi_time_lt H j us (by omega)
  unfold Entries.Current
  rw [hi_len]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨by omega, h2, h3, fun i hi => by rw [← ht i hi]; exact h4 i hi,
      fun _ => by rw [← hi_time_lt H j us hn]; exact h5 (by omega)⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨by omega, h2, h3, fun i hi => by rw [ht i hi]; exact h4 i hi,
      fun _ => by rw [hi_time_lt H j us hn]; exact h5 hn⟩

lemma hi_current_len (H : Entries N) (j : Fin N) (us u : ℝ) (hu : u ≤ us) :
    (hiExt H j us).Current D H.len u ↔ H.Current D H.len u := by
  unfold Entries.Current
  rw [hi_len]
  constructor
  · rintro ⟨-, h2, h3, h4, -⟩
    exact ⟨le_rfl, h2, h3, fun i hi => by rw [← hi_time_lt H j us hi]; exact h4 i hi,
      fun h => absurd h (lt_irrefl _)⟩
  · rintro ⟨-, h2, h3, h4, -⟩
    exact ⟨by omega, h2, h3, fun i hi => by rw [hi_time_lt H j us hi]; exact h4 i hi,
      fun _ => by rw [hi_time_last]; exact hu⟩

lemma hi_current_succ (H : Entries N) (j : Fin N) (us u : ℝ) (hu : u < us) :
    ¬ (hiExt H j us).Current D (H.len + 1) u := by
  intro h
  unfold Entries.Current at h
  have := h.2.2.2.1 H.len (by omega)
  rw [hi_time_last] at this
  linarith

lemma hi_current_le (H : Entries N) (j : Fin N) (us u : ℝ) {n : ℕ} (hn : n ≤ H.len) (hu : u ≤ us) :
    (hiExt H j us).Current D n u ↔ H.Current D n u := by
  rcases lt_or_eq_of_le hn with h | h
  · exact hi_current_lt D H j us u h
  · subst h
    exact hi_current_len D H j us u hu

lemma hi_marked_le (H : Entries N) (j : Fin N) (us : ℝ) {n : ℕ} (hn : n ≤ H.len) {u : ℝ} (hu : u ≤ us)
    (k : Fin N) : (hiExt H j us).Marked D n u k ↔ H.Marked D n u k := by
  have trans : ∀ n' ≤ n, ∀ u' ≤ u, ((hiExt H j us).Current D n' u' ↔ H.Current D n' u') :=
    fun n' hn' u' hu' => hi_current_le D H j us u' (hn'.trans hn) (hu'.trans hu)
  unfold Entries.Marked
  constructor
  · rintro ⟨n', hn', u', hu', hc, V, c, hsz, hlat, hor⟩
    have hn'' : n' ≤ H.len := hn'.trans hn
    rw [hi_before D H j us hn''] at hor
    exact ⟨n', hn', u', hu', (trans n' hn' u' hu').1 hc, V, c, hsz, hlat, hor⟩
  · rintro ⟨n', hn', u', hu', hc, V, c, hsz, hlat, hor⟩
    have hn'' : n' ≤ H.len := hn'.trans hn
    refine ⟨n', hn', u', hu', (trans n' hn' u' hu').2 hc, V, c, hsz, hlat, ?_⟩
    rw [hi_before D H j us hn'']
    exact hor

lemma hi_marked_succ (H : Entries N) (j : Fin N) (us : ℝ) {u : ℝ} (hu : u < us) (k : Fin N) :
    (hiExt H j us).Marked D (H.len + 1) u k ↔ H.Marked D H.len u k := by
  unfold Entries.Marked
  constructor
  · rintro ⟨n', hn', u', hu', hc, V, c, hsz, hlat, hor⟩
    by_cases hn : n' = H.len + 1
    · subst hn
      exact absurd hc (hi_current_succ D H j us u' (lt_of_le_of_lt hu' hu))
    · have hn2 : n' ≤ H.len := by omega
      rw [hi_before D H j us hn2] at hor
      exact ⟨n', hn2, u', hu', (hi_current_le D H j us u' hn2 (hu'.trans hu.le)).1 hc, V, c, hsz, hlat, hor⟩
  · rintro ⟨n', hn', u', hu', hc, V, c, hsz, hlat, hor⟩
    refine ⟨n', by omega, u', hu', (hi_current_le D H j us u' hn' (hu'.trans hu.le)).2 hc, V, c, hsz, hlat, ?_⟩
    rw [hi_before D H j us hn']
    exact hor

end Rules

end ChaosF.Proofs
