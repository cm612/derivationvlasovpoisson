module

public import ChaosF.Gen.Defs
public import ChaosF.Section3.Proofs.HistoryStep

/-! # Part F, Section 3: existence of a history (FILE 5 of the history proof)

Starting from the empty history, the extension step of `HistoryStep` is iterated.  Each step enlarges the set
`before` (the group of the new entry is disjoint from it and contains its representative), so after at most `N`
steps no candidate time remains, and the partial history is a history. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical

variable {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}

/-- The empty history (no entries). -/
def emptyEntries (N : ℕ) (hN : 2 ≤ N) : Entries N := ⟨0, fun _ => ⟨0, by omega⟩, fun _ => 0⟩

lemma hiLast_empty (hN : 2 ≤ N) : hiLast (emptyEntries N hN) = 0 := by
  simp [hiLast, emptyEntries]

lemma hpartial_empty (D : Block N) (hN : 2 ≤ N) : HPartial D (emptyEntries N hN) where
  mono := fun _ j _ hj => absurd hj (Nat.not_lt_zero _)
  range := fun _ hi => absurd hi (Nat.not_lt_zero _)
  new := fun _ hi => absurd hi (Nat.not_lt_zero _)
  cause := fun _ hn => absurd hn (Nat.not_lt_zero _)
  early := by
    intro u hu hlt
    rw [hiLast_empty hN] at hlt
    exact absurd (lt_of_le_of_lt hu.1 hlt) (lt_irrefl _)

/-- Iterate the extension step: strong induction on the number of groups still to enter. -/
theorem exists_aux (D : Block N) (hD : D.Physical T pad f) (hpad : D.tf < pad) (hN : 2 ≤ N) :
    ∀ m : ℕ, ∀ H : Entries N, HPartial D H → N ≤ (H.before D H.len).card + m →
      ∃ H' : Entries N, H'.IsHistory D := by
  intro m
  induction m with
  | zero =>
    intro H hP hcard
    by_cases hne : (HSset D H).Nonempty
    · exfalso
      obtain ⟨u, hu⟩ := hne
      obtain ⟨j, hj, _⟩ := Set.mem_iUnion₂.1 hu.2
      have hss : H.before D H.len ⊂ Finset.univ :=
        (Finset.ssubset_iff_of_subset (Finset.subset_univ _)).2 ⟨j, Finset.mem_univ _, hj⟩
      have hlt := Finset.card_lt_card hss
      simp only [Finset.card_univ, Fintype.card_fin] at hlt
      omega
    · refine ⟨H, isHistory_of_partial D H hP (fun u hu1 hu2 k hk hR => hne ⟨u, ⟨hu1, hu2⟩,
        Set.mem_iUnion₂.2 ⟨k, hk, ⟨⟨(hiLast_nonneg D H hP.range).trans hu1, hu2⟩, hR⟩⟩⟩)⟩
  | succ m ih =>
    intro H hP hcard
    by_cases hne : (HSset D H).Nonempty
    · obtain ⟨j, u, _, hP', hlt⟩ := hist_step D hD hpad hN H hP hne
      exact ih (hiExt H j u) hP' (by omega)
    · refine ⟨H, isHistory_of_partial D H hP (fun u hu1 hu2 k hk hR => hne ⟨u, ⟨hu1, hu2⟩,
        Set.mem_iUnion₂.2 ⟨k, hk, ⟨⟨(hiLast_nonneg D H hP.range).trans hu1, hu2⟩, hR⟩⟩⟩)⟩

/-- **Existence of a history of entries** (the statement of `ChaosF.S3.exists_history`). -/
theorem exists_history_proof {N : ℕ} (hN : 2 ≤ N) {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N)
    (hD : D.Physical T pad f) (hpad : D.tf < pad) (hk : 0 < D.k) :
    ∃ H : Entries N, H.IsHistory D :=
  exists_aux D hD hpad hN N (emptyEntries N hN) (hpartial_empty D hN) (Nat.le_add_left N _)

end ChaosF.Proofs
