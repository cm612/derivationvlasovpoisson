module

public import ChaosF.Section3.Proofs.HistoryLocal
public import ChaosF.Section3.Proofs.HistoryClosed

/-! # Part F, Section 3: basic facts for the bounds of the regular particles (FILE 1 of the regular bounds)

The current set, the entry times, the reference bounds of the velocities and positions of the regular labels. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology
open scoped ENNReal

variable {N : ℕ}

section Entry

lemma rg_csInf_lt_iff {u a : ℝ} (S : Finset ℝ) (hS : (insert a S).Nonempty) :
    u < sInf ((insert a S : Finset ℝ) : Set ℝ) ↔ ∀ x ∈ insert a S, u < x := by
  rw [Finset.Nonempty.csInf_eq_min' hS, Finset.lt_min'_iff]

lemma rg_entry_lt_iff (D : Block N) (H : Entries N) (j : Fin N) {u : ℝ} (hu : u ≤ D.tf) (hj : j ∉ D.O) :
    u < H.entry D j ↔ ∀ i < H.len, j ∈ D.grp (H.rep i) → u < H.time i := by
  unfold Entries.entry
  rw [if_neg hj]
  set S : Finset ℝ := ((Finset.range H.len).filter fun i => j ∈ D.grp (H.rep i)).image H.time with hSdef
  have hset : ({D.tf + 1} ∪ {t | ∃ i < H.len, j ∈ D.grp (H.rep i) ∧ t = H.time i} : Set ℝ) =
      ((insert (D.tf + 1) S : Finset ℝ) : Set ℝ) := by
    ext t
    simp only [hSdef, Finset.coe_insert, Finset.coe_image, Finset.coe_filter, Finset.mem_range,
      Set.mem_union, Set.mem_singleton_iff, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_image]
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

lemma rg_entry_eq_of_mem (D : Block N) (H : Entries N) (hO : GroupClosed D.φ D.t₀ (D.γ 0) D.O) {j k : Fin N}
    (hk : k ∈ D.grp j) : H.entry D k = H.entry D j := by
  by_cases hj : j ∈ D.O
  · have hkO : k ∈ D.O := hO j hj hk
    unfold Entries.entry
    rw [if_pos hkO, if_pos hj]
  · have hkO : k ∉ D.O := fun h => hj (hO k h (mem_grp_symm D hk))
    unfold Entries.entry
    rw [if_neg hj, if_neg hkO]
    congr 1
    ext t
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_setOf_eq]
    constructor
    · rintro (h | ⟨i, hi, hm, ht⟩)
      · exact Or.inl h
      · exact Or.inr ⟨i, hi, mem_grp_trans D hm (mem_grp_symm D hk), ht⟩
    · rintro (h | ⟨i, hi, hm, ht⟩)
      · exact Or.inl h
      · exact Or.inr ⟨i, hi, mem_grp_trans D hm hk, ht⟩

lemma rg_notmem_cur_iff (D : Block N) (H : Entries N) (j : Fin N) {u : ℝ} (hu : u ≤ D.tf) :
    j ∉ H.cur D u ↔ (j ∉ D.O ∧ u < H.entry D j) := by
  by_cases hj : j ∈ D.O
  · have hc : j ∈ H.cur D u := by
      unfold Entries.cur
      exact Finset.mem_union_left _ hj
    exact ⟨fun h => absurd hc h, fun h => absurd hj h.1⟩
  · rw [rg_entry_lt_iff D H j hu hj]
    refine ⟨fun h => ⟨hj, fun i hi hm => ?_⟩, fun h => ?_⟩
    · by_contra hle
      apply h
      unfold Entries.cur
      refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, not_lt.1 hle⟩, hm⟩)
    · intro hc
      unfold Entries.cur at hc
      rcases Finset.mem_union.1 hc with h1 | h2
      · exact hj h1
      · obtain ⟨i, hi', hm⟩ := Finset.mem_biUnion.1 h2
        have hf := Finset.mem_filter.1 hi'
        exact absurd (h.2 i (Finset.mem_range.1 hf.1) hm) (not_lt.2 hf.2)

lemma rg_grp_disj (D : Block N) (H : Entries N) (hO : GroupClosed D.φ D.t₀ (D.γ 0) D.O) {j k : Fin N} {u : ℝ}
    (hj : j ∉ H.cur D u) (hk : k ∈ D.grp j) : k ∉ H.cur D u := by
  intro hk'
  apply hj
  unfold Entries.cur at hk' ⊢
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range] at hk' ⊢
  rcases hk' with hkO | ⟨i, ⟨hi, ht⟩, hm⟩
  · exact Or.inl (hO k hkO (mem_grp_symm D hk))
  · exact Or.inr ⟨i, ⟨hi, ht⟩, mem_grp_trans D hm (mem_grp_symm D hk)⟩

lemma rg_grp_card {m₀ : ℕ} {K CR : ℝ} (D : Block N) (H : Entries N)
    (R : RefTests D.φ D.t₀ D.β D.k (D.γ 0) m₀ K CR D.O) {j : Fin N} {u : ℝ}
    (hj : j ∉ H.cur D u) : (D.grp j).card ≤ m₀ := by
  apply R.size j
  intro hO
  apply hj
  unfold Entries.cur
  exact Finset.mem_union_left _ hO

end Entry

section Clauses

variable {T pad : ℝ} {f : ℝ → Phase → ℝ}

lemma rg_guard_nonneg (k : Cls) : 0 ≤ S3.guard N k := by
  cases k <;> unfold S3.guard S3.sc <;> positivity

lemma rg_pad_pos (D : Block N) (hD : D.Physical T pad f) (hpad : D.tf < pad) : 0 < pad :=
  lt_of_le_of_lt hD.range.1 hpad

lemma rg_t0_mem (D : Block N) (hD : D.Physical T pad f) (hpad : D.tf < pad) :
    D.t₀ ∈ paddedWindow T pad := by
  have hp := rg_pad_pos D hD hpad
  exact ⟨by linarith [hD.start.1], by linarith [hD.start.2]⟩

lemma rg_shift_mem (D : Block N) (hD : D.Physical T pad f) (hpad : D.tf < pad) {x : ℝ} (hx : x ∈ Icc 0 D.tf) :
    D.t₀ + x ∈ paddedWindow T pad := by
  have hp := rg_pad_pos D hD hpad
  exact ⟨by linarith [hD.start.1, hx.1], by linarith [hD.start.2, hx.2]⟩

lemma rg_bar_zero (D : Block N) (hD : D.Physical T pad f) (hpad : D.tf < pad) (j : Fin N) :
    D.bar 0 j = D.γ 0 j := by
  unfold Block.bar ref
  rw [add_zero]
  exact hD.flow.self D.t₀ (rg_t0_mem D hD hpad) _

lemma rg_bar_hasDeriv (D : Block N) (hD : D.Physical T pad f) (hpad : D.tf < pad) (j : Fin N) {x : ℝ}
    (hx : x ∈ Icc 0 D.tf) : HasDerivAt (fun u => (D.bar u j).1) (D.bar x j).2 x := by
  have h1 := hD.flow.deriv D.t₀ (rg_t0_mem D hD hpad) (D.t₀ + x) (rg_shift_mem D hD hpad hx) (D.γ 0 j)
  have h2 : HasDerivAt (fun u : ℝ => D.t₀ + u) 1 x := by
    simpa using (hasDerivAt_id x).const_add D.t₀
  have h3 := h1.scomp x h2
  have h4 := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt x h3
  simpa [Function.comp_def, Block.bar, ref] using h4

lemma rg_vel_lt (D : Block N) (H : Entries N) (hH : H.IsHistory D) {u : ℝ} (hu : u ∈ Icc 0 D.tf) {j : Fin N}
    (hj : u < H.entry D j) : ‖(D.γ u j).2 - (D.bar u j).2‖ < S3.guard N (D.kind j) := by
  have hO : j ∉ D.O := by
    intro hO
    unfold Entries.entry at hj
    rw [if_pos hO] at hj
    linarith [hu.1]
  have hcur : j ∉ H.cur D u := (rg_notmem_cur_iff D H j hu.2).2 ⟨hO, hj⟩
  have h := (hH.complete u hu j hcur).2.1
  exact not_le.1 h

lemma rg_imp_lt (D : Block N) (H : Entries N) (hH : H.IsHistory D) {u : ℝ} (hu : u ∈ Icc 0 D.tf) {j : Fin N}
    (hj : u < H.entry D j) (hns : D.kind j ≠ .secondary) :
    H.Amax D u j < sc (eD (D.g₀ j)) N ∧ H.Cimp D u j < D.δ₀ j + H.Amax D u j := by
  have hO : j ∉ D.O := by
    intro hO
    unfold Entries.entry at hj
    rw [if_pos hO] at hj
    linarith [hu.1]
  have hcur : j ∉ H.cur D u := (rg_notmem_cur_iff D H j hu.2).2 ⟨hO, hj⟩
  have h := (hH.complete u hu j hcur).2.2.2
  have h' : ¬ (sc (eD (D.g₀ j)) N ≤ H.Amax D u j ∨ D.δ₀ j + H.Amax D u j ≤ H.Cimp D u j) :=
    fun hh => h ⟨hns, hh⟩
  push_neg at h'
  exact h'

lemma rg_vel_le (D : Block N) (H : Entries N) (hH : H.IsHistory D) (hD : D.Physical T pad f) (hpad : D.tf < pad)
    {u : ℝ} (hu : u ∈ Icc 0 D.tf) {j : Fin N} (hj : u ≤ H.entry D j) :
    ‖(D.γ u j).2 - (D.bar u j).2‖ ≤ S3.guard N (D.kind j) := by
  rcases hj.lt_or_eq with hlt | heq
  · exact (rg_vel_lt D H hH hu hlt).le
  rcases hu.1.eq_or_lt with h0 | hpos
  · subst h0
    rw [rg_bar_zero D hD hpad j, sub_self, norm_zero]
    exact rg_guard_nonneg _
  · have hg : ContinuousOn (fun x => ‖(D.γ x j).2 - (D.bar x j).2‖) (Icc 0 D.tf) :=
      ((phys_vel D hD j).sub (continuous_snd.comp_continuousOn (bar_contOn D hD hpad j))).norm
    have hgu : ContinuousOn (fun x => ‖(D.γ x j).2 - (D.bar x j).2‖) (Icc 0 u) :=
      hg.mono (Icc_subset_Icc le_rfl hu.2)
    have hS : IsClosed (Icc 0 u ∩ (fun x => ‖(D.γ x j).2 - (D.bar x j).2‖) ⁻¹' Iic (S3.guard N (D.kind j))) :=
      hgu.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hsub : Ico 0 u ⊆ Icc 0 u ∩ (fun x => ‖(D.γ x j).2 - (D.bar x j).2‖) ⁻¹' Iic (S3.guard N (D.kind j)) := by
      intro s hs
      refine ⟨Ico_subset_Icc_self hs, ?_⟩
      have hsu : s < H.entry D j := lt_of_lt_of_eq hs.2 heq
      have hs' : s ∈ Icc 0 D.tf := ⟨hs.1, hs.2.le.trans hu.2⟩
      exact (rg_vel_lt D H hH hs' hsu).le
    have hcl := hS.closure_subset_iff.2 hsub
    rw [closure_Ico hpos.ne] at hcl
    exact (hcl ⟨hu.1, le_rfl⟩).2

lemma rg_pos_le (D : Block N) (H : Entries N) (hH : H.IsHistory D) (hD : D.Physical T pad f) (hpad : D.tf < pad)
    {u : ℝ} (hu : u ∈ Icc 0 D.tf) {j : Fin N} (hj : u ≤ H.entry D j) :
    ‖(D.γ u j).1 - (D.bar u j).1‖ ≤ u * S3.guard N (D.kind j) := by
  have hder : ∀ x ∈ Icc 0 u, HasDerivWithinAt (fun y => (D.γ y j).1 - (D.bar y j).1)
      ((D.γ x j).2 - (D.bar x j).2) (Icc 0 u) x := by
    intro x hx
    have hxT : x ∈ Icc 0 D.tf := ⟨hx.1, hx.2.trans hu.2⟩
    have hA := (hD.system.position j (Finset.mem_univ _) x hxT).mono (Icc_subset_Icc_right hu.2)
    have hB := (rg_bar_hasDeriv D hD hpad j hxT).hasDerivWithinAt (s := Icc 0 u)
    exact hA.sub hB
  have hbound : ∀ x ∈ Icc 0 u, ‖(D.γ x j).2 - (D.bar x j).2‖ ≤ S3.guard N (D.kind j) := fun x hx =>
    rg_vel_le D H hH hD hpad ⟨hx.1, hx.2.trans hu.2⟩ (hx.2.trans hj)
  have h0 : (0 : ℝ) ∈ Icc 0 u := ⟨le_rfl, hu.1⟩
  have hu' : u ∈ Icc 0 u := ⟨hu.1, le_rfl⟩
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound (convex_Icc 0 u) h0 hu'
  rw [rg_bar_zero D hD hpad j, sub_self, sub_zero, sub_zero, Real.norm_of_nonneg hu.1] at key
  rw [mul_comm]
  exact key

end Clauses

end ChaosF.Proofs
