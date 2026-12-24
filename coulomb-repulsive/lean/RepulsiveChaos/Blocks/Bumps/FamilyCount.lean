module
public import RepulsiveChaos.Blocks.Bumps.FamilyBase

/-! # Part EB (continued): counting and separation of the encounter entries (EB1b, EB1c, EB1d). -/

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open MeasureTheory Set Classical
open scoped ENNReal

variable {N : ℕ}

theorem mem_encList {es : List (GroupEntry N)} {p : GroupEntry N × Fin N} :
    p ∈ encList es ↔ p.1 ∈ es ∧ ∃ i, p.1.cause = EntryCause.encounter i p.2 := by
  induction es with
  | nil => simp [encList]
  | cons e es ih =>
    cases hc : e.cause with
    | velocity j =>
      simp only [encList, List.filterMap_cons, hc] at ih ⊢
      rw [ih]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨List.mem_cons_of_mem _ h1, h2⟩
      · rintro ⟨h1, h2⟩
        rcases List.mem_cons.1 h1 with rfl | h1
        · simp [hc] at h2
        · exact ⟨h1, h2⟩
    | encounter i j =>
      simp only [encList, List.filterMap_cons, hc] at ih ⊢
      rw [List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨List.mem_cons_self, i, by simp [hc]⟩
        · exact ⟨List.mem_cons_of_mem _ h1, h2⟩
      · rintro ⟨h1, h2⟩
        rcases List.mem_cons.1 h1 with rfl | h1
        · left
          obtain ⟨i', hi'⟩ := h2
          simp only [hc, EntryCause.encounter.injEq] at hi'
          exact Prod.ext rfl hi'.2.symm
        · exact Or.inr ⟨h1, h2⟩

/-- Labels of the entries of `es` (from `init`) are disjoint from the earlier labels; counting form. -/
theorem encList_card_aux (δ : ℝ) (Z : Config N) (es : List (GroupEntry N)) (init : Finset (Fin N))
    (H : ∀ l (hl : l < es.length),
      Disjoint (((es.take l).map GroupEntry.labels).foldl (· ∪ ·) init) es[l].labels)
    (hgrp : ∀ e ∈ es, ∀ i j, e.cause = EntryCause.encounter i j → e.labels = launchGroup δ Z j) :
    (encList es).length + init.card ≤ ((es.map GroupEntry.labels).foldl (· ∪ ·) init).card := by
  induction es generalizing init with
  | nil => simp [encList]
  | cons e es ih =>
    have H' : ∀ l (hl : l < es.length),
        Disjoint (((es.take l).map GroupEntry.labels).foldl (· ∪ ·) (init ∪ e.labels)) es[l].labels := by
      intro l hl
      have h := H (l+1) (Nat.succ_lt_succ hl)
      simpa [List.take_succ_cons, List.foldl_cons] using h
    have hgrp' : ∀ e' ∈ es, ∀ i j, e'.cause = EntryCause.encounter i j → e'.labels = launchGroup δ Z j :=
      fun e' he' => hgrp e' (List.mem_cons_of_mem _ he')
    have IH := ih (init ∪ e.labels) H' hgrp'
    have hfold : ((e :: es).map GroupEntry.labels).foldl (· ∪ ·) init =
        ((es.map GroupEntry.labels).foldl (· ∪ ·) (init ∪ e.labels)) := by
      simp [List.foldl_cons]
    rw [hfold]
    cases hc : e.cause with
    | velocity j =>
      have hl : encList (e :: es) = encList es := by simp [encList, List.filterMap_cons, hc]
      rw [hl]
      have : init.card ≤ (init ∪ e.labels).card := Finset.card_le_card Finset.subset_union_left
      omega
    | encounter i j =>
      have hl : encList (e :: es) = (e, j) :: encList es := by simp [encList, List.filterMap_cons, hc]
      rw [hl, List.length_cons]
      have hd : Disjoint init e.labels := by
        have h0 := H 0 (by simp)
        simpa using h0
      have hj : j ∈ e.labels := by
        rw [hgrp e (List.mem_cons_self) i j hc]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
      have hcard : (init ∪ e.labels).card = init.card + e.labels.card :=
        Finset.card_union_of_disjoint hd
      have hpos : 0 < e.labels.card := Finset.card_pos.2 ⟨j, hj⟩
      omega

/-- Every encounter entry's labels are disjoint from the initial set of its trace (counting aux. for EB1c). -/
theorem encList_disj_aux (δ : ℝ) (Z : Config N) (es : List (GroupEntry N)) (init : Finset (Fin N))
    (H : ∀ l (hl : l < es.length),
      Disjoint (((es.take l).map GroupEntry.labels).foldl (· ∪ ·) init) es[l].labels) :
    ∀ x ∈ encList es, Disjoint init x.1.labels := by
  induction es generalizing init with
  | nil => simp [encList]
  | cons e es ih =>
    have H' : ∀ l (hl : l < es.length),
        Disjoint (((es.take l).map GroupEntry.labels).foldl (· ∪ ·) (init ∪ e.labels)) es[l].labels := by
      intro l hl
      have h := H (l+1) (Nat.succ_lt_succ hl)
      simpa [List.take_succ_cons, List.foldl_cons] using h
    intro x hx
    cases hc : e.cause with
    | velocity j =>
      simp only [encList, List.filterMap_cons, hc] at hx
      have hx' := ih (init ∪ e.labels) H' x hx
      exact Disjoint.mono_left Finset.subset_union_left hx'
    | encounter i j =>
      simp only [encList, List.filterMap_cons, hc, List.mem_cons] at hx
      rcases hx with rfl | hx
      · have h0 := H 0 (by simp)
        simpa using h0
      · have hx' := ih (init ∪ e.labels) H' x hx
        exact Disjoint.mono_left Finset.subset_union_left hx'

theorem encList_pairwise_aux (δ : ℝ) (Z : Config N) (es : List (GroupEntry N)) (init : Finset (Fin N))
    (H : ∀ l (hl : l < es.length),
      Disjoint (((es.take l).map GroupEntry.labels).foldl (· ∪ ·) init) es[l].labels)
    (hgrp : ∀ e ∈ es, ∀ i j, e.cause = EntryCause.encounter i j → e.labels = launchGroup δ Z j) :
    (encList es).Pairwise (fun p q => ¬ sameLaunchGroup δ Z p.2 q.2) := by
  induction es generalizing init with
  | nil => simp [encList]
  | cons e es ih =>
    have H' : ∀ l (hl : l < es.length),
        Disjoint (((es.take l).map GroupEntry.labels).foldl (· ∪ ·) (init ∪ e.labels)) es[l].labels := by
      intro l hl
      have h := H (l+1) (Nat.succ_lt_succ hl)
      simpa [List.take_succ_cons, List.foldl_cons] using h
    have hgrp' : ∀ e' ∈ es, ∀ i j, e'.cause = EntryCause.encounter i j → e'.labels = launchGroup δ Z j :=
      fun e' he' => hgrp e' (List.mem_cons_of_mem _ he')
    cases hc : e.cause with
    | velocity j =>
      have hl : encList (e :: es) = encList es := by simp [encList, List.filterMap_cons, hc]
      rw [hl]
      exact ih (init ∪ e.labels) H' hgrp'
    | encounter i j =>
      have hl : encList (e :: es) = (e, j) :: encList es := by simp [encList, List.filterMap_cons, hc]
      rw [hl, List.pairwise_cons]
      refine ⟨?_, ih (init ∪ e.labels) H' hgrp'⟩
      intro y hy
      obtain ⟨hy1, i', hi'⟩ := mem_encList.1 hy
      have hD := encList_disj_aux δ Z es (init ∪ e.labels) H' y hy
      have hyg := hgrp' y.1 hy1 i' y.2 hi'
      have he := hgrp e List.mem_cons_self i j hc
      intro hsame
      have heq := launchGroup_eq_of_same δ Z hsame
      have hmem2 : y.2 ∈ e.labels := by
        rw [he, ← heq]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
      have hmem : y.2 ∈ y.1.labels := by
        rw [hyg]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
      exact Finset.disjoint_left.1 hD (Finset.mem_union_right init hmem2) hmem

theorem trace_disjoint {b : PhysicalBlock N} {es : List (GroupEntry N)} (hes : EntryTraceValid b es) :
    ∀ l (hl : l < es.length),
      Disjoint (((es.take l).map GroupEntry.labels).foldl (· ∪ ·) (initialBlockSet b)) es[l].labels :=
  fun l hl => (hes.1 l hl).2.1

theorem trace_group {b : PhysicalBlock N} {es : List (GroupEntry N)} (hes : EntryTraceValid b es) :
    ∀ e ∈ es, ∀ i j, e.cause = EntryCause.encounter i j → e.labels = launchGroup b.δ (blockInitial b) j := by
  intro e he i j hc
  obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.1 he
  rw [(hes.1 l hl).2.2.1, hc]
  rfl

/-- (EB1b) Count: the number of encounter entries is at most the active set at the end. -/
theorem encList_length_le (b : PhysicalBlock N) (es : List (GroupEntry N)) (hes : EntryTraceValid b es)
    (hall : ∀ e ∈ es, e.time ≤ b.len) :
    (encList es).length ≤ (blockActive b es b.len).card := by
  have hA := encList_card_aux b.δ (blockInitial b) es (initialBlockSet b) (trace_disjoint hes) (trace_group hes)
  have hact : blockActive b es b.len = (es.map GroupEntry.labels).foldl (· ∪ ·) (initialBlockSet b) := by
    unfold blockActive activePrefix
    rw [List.filter_eq_self.2 (fun e he => by simpa using hall e he)]
  rw [hact]
  omega

/-- (EB1c) Distinct encounter entries have encountered labels in different launch groups. -/
theorem encList_not_sameGroup (b : PhysicalBlock N) (es : List (GroupEntry N)) (hes : EntryTraceValid b es)
    (a a' : ℕ) (ha : a < (encList es).length) (ha' : a' < (encList es).length) (hne : a ≠ a') :
    ¬ sameLaunchGroup b.δ (blockInitial b) (encList es)[a].2 (encList es)[a'].2 := by
  have hP := encList_pairwise_aux b.δ (blockInitial b) es (initialBlockSet b) (trace_disjoint hes) (trace_group hes)
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact (List.pairwise_iff_getElem.1 hP) a a' ha ha' h
  · intro hs
    exact (List.pairwise_iff_getElem.1 hP) a' a ha' ha h
      ((sameLaunchGroup_equivalence b.δ (blockInitial b)).symm hs)

theorem bump_scales_pos (b : PhysicalBlock N) (hN : 1 ≤ N) : 0 < bumpW b.δ N ∧ 0 < blockH N := by
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN
  refine ⟨?_, ?_⟩
  · unfold bumpW; exact Real.rpow_pos_of_pos (by linarith) _
  · unfold blockH; exact Real.sqrt_pos.2 (by unfold spacingD; exact Real.rpow_pos_of_pos (by linarith) _)

/-- (EB1d) Separation of the centres of encountered labels in different launch groups. -/
theorem encCenter_separated (b : PhysicalBlock N) (hN : 1 ≤ N) (j j' : Fin N)
    (h : ¬ sameLaunchGroup b.δ (blockInitial b) j j') :
    1 ≤ phaseEuclideanNorm (encCenter b j - encCenter b j') := by
  obtain ⟨hW, hH⟩ := bump_scales_pos b hN
  have hHW : 0 < blockH N * bumpW b.δ N := mul_pos hH hW
  have hnot : ¬ (pairDist (blockInitial b) j j' ≤ 100*blockH N*bumpW b.δ N ∧
      pairSpeed (blockInitial b) j j' ≤ 100*bumpW b.δ N) :=
    fun hE => h (Relation.ReflTransGen.single hE)
  have hx : ‖(encCenter b j - encCenter b j').1‖ =
      (blockH N * bumpW b.δ N)⁻¹ * pairDist (blockInitial b) j j' := by
    simp only [encCenter, Prod.fst_sub, pairDist]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hHW.le)]
  have hy : ‖(encCenter b j - encCenter b j').2‖ =
      (bumpW b.δ N)⁻¹ * pairSpeed (blockInitial b) j j' := by
    simp only [encCenter, Prod.snd_sub, pairSpeed]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hW.le)]
  unfold phaseEuclideanNorm
  rw [Real.le_sqrt zero_le_one (by positivity), hx, hy]
  rcases not_and_or.1 hnot with hP | hQ
  · simp only [not_le] at hP
    have h1 : 100 < (blockH N * bumpW b.δ N)⁻¹ * pairDist (blockInitial b) j j' := by
      rw [inv_mul_eq_div, lt_div_iff₀ hHW]; nlinarith
    nlinarith [sq_nonneg ((bumpW b.δ N)⁻¹ * pairSpeed (blockInitial b) j j')]
  · simp only [not_le] at hQ
    have h1 : 100 < (bumpW b.δ N)⁻¹ * pairSpeed (blockInitial b) j j' := by
      rw [inv_mul_eq_div, lt_div_iff₀ hW]; nlinarith
    nlinarith [sq_nonneg ((blockH N * bumpW b.δ N)⁻¹ * pairDist (blockInitial b) j j')]

end RepulsiveChaos.BlockTestSplit
