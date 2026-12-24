module

public import ChaosF.Section3.MixedDefs

/-! # Part F, Section 3: deterministic counting of the entries (prefix `cc_`) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

section Count
variable (D : Block N) (H : Entries N)

/-- The groups of two entries before the later one are disjoint from the current set of the later entry. -/
lemma cc_grp_before_disj (n : ℕ) (hO : GroupClosed D.φ D.t₀ (D.γ 0) D.O) {j x : Fin N}
    (hj : j ∉ H.before D n) (hx : x ∈ D.grp j) : x ∉ H.before D n := by
  intro h
  apply hj
  unfold Entries.before at h ⊢
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range] at h ⊢
  rcases h with h | ⟨k, hk, hxk⟩
  · exact Or.inl (hO x h (mem_grp_symm D hx))
  · right
    refine ⟨k, hk, ?_⟩
    exact mem_grp_trans D hxk (mem_grp_symm D hx)

/-- The current set before the entry `n`, when `n` is an actual entry, is the set before `n` plus the group of `n`. -/
lemma cc_before_succ (n : ℕ) (hn : n < H.len) :
    H.before D (n + 1) = H.before D n ∪ D.grp (H.rep n) := by
  unfold Entries.before
  have h1 : min (n + 1) H.len = n + 1 := by omega
  have h2 : min n H.len = n := by omega
  rw [h1, h2, Finset.range_add_one, Finset.biUnion_insert]
  ext x
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro (h | h | ⟨k, hk, hk'⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr ⟨k, hk, hk'⟩)
  · rintro ((h | ⟨k, hk, hk'⟩) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨k, hk, hk'⟩)
    · exact Or.inr (Or.inl h)

/-- Each entry adds at most `m₀` labels to the current set (`card_step`, deterministic part). -/
lemma cc_card_before_succ (n : ℕ) (hn : n < H.len) (m₀ : ℕ) (hO : D.O ⊆ H.before D n)
    (hnew : H.rep n ∉ H.before D n) (hsize : ∀ i, i ∉ D.O → (D.grp i).card ≤ m₀) :
    ((H.before D (n + 1)).card : ℝ) ≤ ((H.before D n).card : ℝ) + m₀ := by
  have hrep : H.rep n ∉ D.O := fun h => hnew (hO h)
  rw [cc_before_succ D H n hn]
  have h1 := Finset.card_union_le (H.before D n) (D.grp (H.rep n))
  have h2 : ((D.grp (H.rep n)).card : ℝ) ≤ m₀ := by exact_mod_cast hsize _ hrep
  have h3 : ((H.before D n ∪ D.grp (H.rep n)).card : ℝ) ≤ ((H.before D n).card : ℝ) + ((D.grp (H.rep n)).card : ℝ) := by
    exact_mod_cast h1
  linarith

/-- Marking is monotone in the number of entries and in the time. -/
lemma cc_marked_mono {n n' : ℕ} {u u' : ℝ} {j : Fin N} (hn : n ≤ n') (hu : u ≤ u')
    (h : H.Marked D n u j) : H.Marked D n' u' j := by
  obtain ⟨m, hm, u0, hu0, rest⟩ := h
  exact ⟨m, hm.trans hn, u0, hu0.trans hu, rest⟩

/-- A mark entry `i < n` has a label `j`, outside `O`, marked at `(n,t)` whose group contains the group of `i`. -/
lemma cc_mark_label (hH : H.IsHistory D) (hO : GroupClosed D.φ D.t₀ (D.γ 0) D.O) {n i : ℕ} {t : ℝ} (hi : i < n) (hil : i < H.len)
    (ht : H.time i ≤ t) (hmk : H.ByMark D i) {x : Fin N} (hx : x ∈ D.grp (H.rep i)) :
    ∃ j, H.Marked D n t j ∧ j ∉ D.O ∧ x ∈ D.grp j := by
  obtain ⟨j, hj, hm⟩ := hmk
  refine ⟨j, cc_marked_mono D H (by omega) ht hm, ?_, mem_grp_trans D (mem_grp_symm D hj) hx⟩
  intro hjO
  have hrep : H.rep i ∈ D.grp j := mem_grp_symm D hj
  have hrepO : H.rep i ∈ D.O := hO j hjO hrep
  exact hH.new i hil (Finset.mem_union_left _ hrepO)

/-- The labels of the mark entries before `n` are at most `m₀` times the number of marked labels outside `O`. -/
lemma cc_enteredBy_mark_card (hH : H.IsHistory D) (hO : GroupClosed D.φ D.t₀ (D.γ 0) D.O) (m₀ : ℕ)
    (hsize : ∀ i, i ∉ D.O → (D.grp i).card ≤ m₀) {n : ℕ} {t : ℝ} (hn : n ≤ H.len) (ht : ∀ i < n, H.time i ≤ t) :
    ((H.enteredBy D (H.ByMark D) n).card : ℝ) ≤
      (m₀ : ℝ) * ((Finset.univ.filter fun j => H.Marked D n t j ∧ j ∉ D.O).card : ℝ) := by
  set M' := Finset.univ.filter fun j => H.Marked D n t j ∧ j ∉ D.O with hM'
  have hsub : H.enteredBy D (H.ByMark D) n ⊆ M'.biUnion fun j => D.grp j := by
    intro x hx
    unfold Entries.enteredBy at hx
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range] at hx
    obtain ⟨i, ⟨hi, hmk⟩, hxi⟩ := hx
    have hi' : i < n := (lt_min_iff.1 hi).1
    have hil : i < H.len := (lt_min_iff.1 hi).2
    obtain ⟨j, hjM, hjO, hxj⟩ := cc_mark_label D H hH hO hi' hil (ht i hi') hmk hxi
    simp only [Finset.mem_biUnion]
    exact ⟨j, by simp [hM', hjM, hjO], hxj⟩
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le (s := M') (t := fun j => D.grp j))
  have h2 : ∑ j ∈ M', (D.grp j).card ≤ m₀ * M'.card := by
    have : ∑ j ∈ M', (D.grp j).card ≤ ∑ _j ∈ M', m₀ := by
      apply Finset.sum_le_sum
      intro j hj
      simp only [hM', Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact hsize j hj.2
    simpa [Finset.sum_const, smul_eq_mul, mul_comm] using this
  have h5 : (H.enteredBy D (H.ByMark D) n).card ≤ m₀ * M'.card := h1.trans h2
  exact_mod_cast h5

end Count

end ChaosF.Proofs
