module

public import ChaosF.Section9.Proofs.LngBInhEncData

/-! # Part F, Section 9: levels before an encounter entry (L10204–10272) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries)
open S9 Set Classical

variable {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}

/-- The sets before the entries are monotone in the entry number. -/
lemma lngB_inh_enc_before_mono {D : Block N} {H : Entries N} {n m : ℕ} (h : n ≤ m) : before D H n ⊆ before D H m := by
  intro x hx
  unfold S9.before at hx ⊢
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range] at hx ⊢
  rcases hx with hx | ⟨k, hk, hxk⟩
  · exact Or.inl hx
  · exact Or.inr ⟨k, lt_of_lt_of_le hk (min_le_min_right _ h), hxk⟩

/-- Before the time `t' < t_α`, the labels of `before n` and of `before α` with entry at most `t'` agree. -/
lemma lngB_inh_enc_members {D : Block N} {H : Entries N} (hH : IsHistory D H) (hD : Physical D T pad f) {α n : ℕ}
    (hαn : α ≤ n) (hαl : α < H.len) {t' : ℝ} (ht' : t' < H.time α) :
    Sparse.members (before D H n) (entry D H) t' = Sparse.members (before D H α) (entry D H) t' := by
  ext x
  simp only [Sparse.members, Finset.mem_filter]
  constructor
  · rintro ⟨hx, hle⟩
    refine ⟨?_, hle⟩
    unfold S9.before at hx ⊢
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range] at hx ⊢
    rcases hx with hO | ⟨k, hk, hxk⟩
    · exact Or.inl hO
    · by_cases hkα : k < α
      · exact Or.inr ⟨k, lt_min hkα (lt_trans hkα hαl), hxk⟩
      · have hkα' : α ≤ k := Nat.le_of_not_gt hkα
        have hkl : k < H.len := lt_of_lt_of_le hk (min_le_right _ _)
        have h1 := hH.mono α k hkα' hkl
        have h2 := lngB_inh_enc_entry_group hH hD.omitted hkl hxk
        linarith
  · rintro ⟨hx, hle⟩
    exact ⟨lngB_inh_enc_before_mono hαn hx, hle⟩

/-- The level before the entry `n` agrees with the level before the entry `α`, at the times `u < t_α`. -/
lemma lngB_inh_enc_level {D : Block N} {H : Entries N} (hH : IsHistory D H) (hD : Physical D T pad f) {α n : ℕ}
    (hαn : α ≤ n) (hαl : α < H.len) {u : ℝ} (hu : u < H.time α) (z : Phase) :
    Sparse.level (par D) (before D H n) (entry D H) D.γ u z = Sparse.level (par D) (before D H α) (entry D H) D.γ u z := by
  have hm : ∀ t', t' ≤ u → Sparse.members (before D H n) (entry D H) t' =
      Sparse.members (before D H α) (entry D H) t' := fun t' ht' => lngB_inh_enc_members hH hD hαn hαl (lt_of_le_of_lt ht' hu)
  have hC1 : ∀ V c, Sparse.Crowded1 (par D) (before D H n) (entry D H) D.γ u V c ↔
      Sparse.Crowded1 (par D) (before D H α) (entry D H) D.γ u V c := by
    intro V c
    unfold Sparse.Crowded1
    constructor
    · rintro ⟨h1, h2, h3, t', ht', hc⟩
      refine ⟨h1, h2, h3, t', ht', ?_⟩
      rw [← hm t' ht'.2]
      exact hc
    · rintro ⟨h1, h2, h3, t', ht', hc⟩
      refine ⟨h1, h2, h3, t', ht', ?_⟩
      rw [hm t' ht'.2]
      exact hc
  have hC2 : ∀ V a c, Sparse.Crowded2 (par D) (before D H n) (entry D H) D.γ u V a c ↔
      Sparse.Crowded2 (par D) (before D H α) (entry D H) D.γ u V a c := by
    intro V a c
    unfold Sparse.Crowded2
    constructor
    · rintro ⟨h1, h2, h3, h4, t', ht', ht'u, hc⟩
      refine ⟨h1, h2, h3, h4, t', ht', ht'u, ?_⟩
      rw [← hm t' ht'u]
      exact hc
    · rintro ⟨h1, h2, h3, h4, t', ht', ht'u, hc⟩
      refine ⟨h1, h2, h3, h4, t', ht', ht'u, ?_⟩
      rw [hm t' ht'u]
      exact hc
  unfold Sparse.level
  congr 1
  ext r
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ((h | ⟨V, c, h1, h2⟩) | ⟨V, a, c, h1, h2⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨V, c, (hC1 V c).1 h1, h2⟩)
    · exact Or.inr ⟨V, a, c, (hC2 V a c).1 h1, h2⟩
  · rintro ((h | ⟨V, c, h1, h2⟩) | ⟨V, a, c, h1, h2⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨V, c, (hC1 V c).2 h1, h2⟩)
    · exact Or.inr ⟨V, a, c, (hC2 V a c).2 h1, h2⟩

end ChaosF.Proofs
