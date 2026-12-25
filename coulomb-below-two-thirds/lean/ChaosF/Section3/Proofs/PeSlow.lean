module

public import ChaosF.Section3.Proofs.PeCount
public import ChaosF.Section3.Proofs.RbFaster

/-! # Part F, Section 3: the slow primary groups of `push_entries` (prefix `pe_`)

* `pe_before`: a label entered before the time of the `i`-th entry is in the current set before `i`
  (`IsHistory`-free part of the argument of `pe_slow_one`: the labels with `H.entry D l < H.time i`
  are in `H.before D i`).
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology Finset
open Entries VisitTest

variable {N : ℕ}

/-- A label entered strictly before the time of the `i`-th entry belongs to the set `before i`
(`pe_before`). The hypothesis `IsHistory` gives the range of the times and their monotonicity. -/
lemma pe_before (D : Block N) (H : Entries N) (hH : H.IsHistory D) (i : ℕ) (hi : i < H.len)
    (l : Fin N) (hent : H.entry D l < H.time i) : l ∈ H.before D i := by
  unfold Entries.before
  rw [Finset.mem_union]
  by_cases hO : l ∈ D.O
  · exact Or.inl hO
  right
  unfold Entries.entry at hent
  simp only [hO, ↓reduceIte] at hent
  have hne : ({D.tf + 1} ∪ {t | ∃ i' < H.len, l ∈ D.grp (H.rep i') ∧ t = H.time i'} : Set ℝ).Nonempty :=
    ⟨D.tf + 1, Or.inl rfl⟩
  obtain ⟨t, ht, htlt⟩ := exists_lt_of_csInf_lt hne hent
  rcases ht with ht | ht
  · have htf : t = D.tf + 1 := ht
    have hrg := hH.range i hi
    rw [htf] at htlt
    linarith [hrg.2]
  · obtain ⟨i', hi', hli', rfl⟩ := ht
    have hik : i' < i := by
      by_contra hc
      have hmono := hH.mono i i' (not_lt.1 hc) hi'
      linarith
    exact Finset.mem_biUnion.2 ⟨i', Finset.mem_range.2 (lt_min hik hi'), hli'⟩

end ChaosF.Proofs
