module

public import ChaosF.Section9.LongDefs
public import ChaosF.Section3.Proofs.RegBasic

/-! # Growing sets and long prefixes

The finite minimum argument of Section 3 applies to long groups. At a prefix
time some simultaneous entries may still be pending. The identity with the
unrestricted current set therefore uses a strict upper endpoint. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries)
open S9 MeasureTheory Set Classical

variable {N : ℕ}

lemma lngB_entry_lt_iff (D : Block N) (H : Entries N) (j : Fin N) {u : ℝ} (hu : u ≤ D.tf) (hj : j ∉ D.O) :
    u < entry D H j ↔ ∀ i < H.len, j ∈ grp D (H.rep i) → u < H.time i := by
  unfold S9.entry
  rw [ite_eq_right hj]
  set S : Finset ℝ := ((Finset.range H.len).filter fun i => j ∈ grp D (H.rep i)).image H.time with hSdef
  have hset : ({D.tf + 1} ∪ {t | ∃ i < H.len, j ∈ grp D (H.rep i) ∧ t = H.time i} : Set ℝ) =
      ((insert (D.tf + 1) S : Finset ℝ) : Set ℝ) := by
    ext t
    simp only [hSdef, Finset.coe_insert, Finset.coe_image, Finset.coe_filter, Finset.mem_range,
      Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_image]
    constructor
    · rintro (rfl | ⟨i, hi, hm, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨i, ⟨hi, hm⟩, rfl⟩
    · rintro (rfl | ⟨i, ⟨hi, hm⟩, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨i, hi, hm, rfl⟩
  rw [hset, rg_csInf_lt_iff S (Finset.insert_nonempty _ _)]
  simp only [hSdef, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · intro h i hi hm
    exact (h (H.time i) (Or.inr ⟨i, ⟨hi, hm⟩, rfl⟩))
  · intro h x hx
    rcases hx with rfl | ⟨i, ⟨hi, hm⟩, rfl⟩
    · linarith
    · exact h i hi hm

lemma lngB_mem_cur (D : Block N) (H : Entries N) (j : Fin N) {u : ℝ} (hu : u ∈ Icc 0 D.tf) :
    j ∈ cur D H u ↔ entry D H j ≤ u := by
  by_cases hj : j ∈ D.O
  · exact iff_of_true (Finset.mem_union_left _ hj) (by simpa [entry, hj] using hu.1)
  rw [← not_lt, lngB_entry_lt_iff D H j hu.2 hj]
  simp only [cur, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range,
    hj, false_or]
  push Not
  exact exists_congr fun i => ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩

lemma lngB_cur_subset (D : Block N) (H : Entries N) (hH : IsHistory D H)
    {n : ℕ} {t u : ℝ} (hc : Current D H n t) (hu : u < t) :
    cur D H u ⊆ before D H n := by
  intro i hi
  simp only [cur, before, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_range, min_eq_left hc.1] at hi ⊢
  rcases hi with h | ⟨k, ⟨hk, hk'⟩, hmem⟩
  · exact Or.inl h
  refine Or.inr ⟨k, ?_, hmem⟩
  by_contra! hnk
  exact (not_le_of_gt hu) ((hc.2.2.2.2 (hnk.trans_lt hk)).trans ((hH.mono n k hnk hk).trans hk'))

lemma lngB_members_prefix (D : Block N) (H : Entries N) (hH : IsHistory D H)
    {n : ℕ} {t u : ℝ} (hc : Current D H n t) (hu : u ∈ Ico 0 t) :
    Sparse.members (before D H n) (entry D H) u = cur D H u := by
  ext i
  rw [Sparse.members, Finset.mem_filter,
    ← lngB_mem_cur D H i ⟨hu.1, hu.2.le.trans hc.2.2.1⟩]
  exact and_iff_right_of_imp (fun hi => lngB_cur_subset D H hH hc hu.2 hi)

lemma lngB_members_full (D : Block N) (H : Entries N) {u : ℝ} (hu : u ∈ Icc 0 D.tf) :
    Sparse.members (before D H H.len) (entry D H) u = cur D H u := by
  ext i
  rw [Sparse.members, Finset.mem_filter, ← lngB_mem_cur D H i hu]
  refine and_iff_right_of_imp ?_
  simp only [cur, before, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_range, min_self]
  rintro (h | ⟨k, ⟨hk, _⟩, h⟩)
  · exact Or.inl h
  · exact Or.inr ⟨k, hk, h⟩

/-- The absolute exterior row dominates the acceleration in the work estimate. -/
lemma lngB_acc_le (D : Block N) (u : ℝ) (A : Finset (Fin N)) :
    ∑ i ∈ A, ‖Work.acc D.ζ D.ε A (D.γ u) i‖ ≤
      ∑ i ∈ A, ∑ j ∈ Finset.univ.filter (fun j => j ∉ A), D.F u i j := by
  refine Finset.sum_le_sum fun i hi => ?_
  have he : (Finset.univ.filter fun j => j ∉ A ∧ j ≠ i) =
      Finset.univ.filter fun j => j ∉ A := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_iff_left_of_imp (fun hj hji => hj (hji.symm ▸ hi))
  have hq : 0 ≤ charge N := by unfold charge; positivity
  unfold Work.acc S3.Block.F Sparse.pairF
  rw [he, norm_smul, Real.norm_of_nonneg hq, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) hq

end ChaosF.Proofs
