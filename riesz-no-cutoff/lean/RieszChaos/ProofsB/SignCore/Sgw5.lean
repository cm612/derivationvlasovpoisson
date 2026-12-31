module

public import RieszChaos.ProofsB.SignCore.Sgw5B

/-! # G5, the hull bound (prefix `sgw5`). -/

@[expose] public section
open Finset
open scoped Classical

namespace RieszChaos.ProofsB

/-- The summand of the pair `p = (𝓕, g)`: the product over the union of the pieces. -/
noncomputable def sgw5H {ι L : Type*} [Fintype ι] [DecidableEq ι] [Fintype L]
    (ω : Sym2 (ι ⊕ L) → ℝ) (m : ℕ) (E : Finset ι)
    (p : Finset (Finset ι) × (Finset ι → Finset (Sym2 (ι ⊕ L)))) : ℝ :=
  if sgw5Valid (L := L) m E p then ∏ e ∈ Finset.univ.biUnion p.2, ω e else 0

theorem sgw5_fam_le {ι L : Type*} [Fintype ι] [DecidableEq ι] [Fintype L]
    {ω : Sym2 (ι ⊕ L) → ℝ} (h0 : ∀ e, 0 ≤ ω e) (h1 : ∀ e, ω e ≤ 1) (m : ℕ) (E : Finset ι)
    (𝓕 : Finset (Finset ι)) :
    (if SgqConn 𝓕 ∧ E ⊆ 𝓕.sup id then ∏ F ∈ 𝓕, sgwBlock ω m F else 0) ≤
      ∑ g, sgw5H ω m E (𝓕, g) := by
  by_cases hc : SgqConn 𝓕 ∧ E ⊆ 𝓕.sup id
  · rw [if_pos hc]
    have hexp : ∏ F ∈ 𝓕, sgwBlock ω m F = ∑ g ∈ Fintype.piFinset
        (fun F => if F ∈ 𝓕 then sgw5T (L := L) m F else {∅}), ∏ F, ∏ e ∈ g F, ω e :=
      sgw5_expand ω 𝓕 (fun F => sgw5T (L := L) m F) (fun F => sgwBlock ω m F)
        (fun F _ => sgw5_block_eq ω m F)
    rw [hexp]
    have hsub : ∑ g ∈ Fintype.piFinset (fun F => if F ∈ 𝓕 then sgw5T (L := L) m F else {∅}),
        sgw5H ω m E (𝓕, g) = ∑ g, sgw5H ω m E (𝓕, g) :=
      Finset.sum_subset (Finset.subset_univ _) (fun g _ hg => by
        unfold sgw5H
        rw [if_neg]
        intro hv
        unfold sgw5Valid at hv
        exact hg hv.2)
    rw [← hsub]
    apply Finset.sum_le_sum
    intro g hg
    have hv : sgw5Valid (L := L) m E (𝓕, g) := by
      unfold sgw5Valid
      exact ⟨hc, hg⟩
    unfold sgw5H
    rw [if_pos hv]
    exact sgw5_prod_biUnion_le ω h0 h1 Finset.univ g
  · rw [if_neg hc]
    exact Finset.sum_nonneg (fun g _ => by
      unfold sgw5H
      split_ifs
      · exact Finset.prod_nonneg fun e _ => h0 e
      · exact le_rfl)

/-- G5. The generated weight of the abstract accounting is of the same form. -/
theorem sgw_hull (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ) : ∃ (K : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ {L : Type} [Fintype L] {ω : Sym2 (ι ⊕ L) → ℝ}, (∀ e, 0 ≤ ω e ∧ ω e ≤ 1) →
      ∀ E : Finset ι, sgqHull (sgwBlock ω m) E ≤ C * sgwBlock ω K E := by
  refine ⟨Fintype.card (Finset ι) * m,
    ((2 ^ Fintype.card (Finset ι) * (2 ^ (Fintype.card (Finset ι) * m)) ^ Fintype.card (Finset ι) :
      ℕ) : ℝ), Nat.cast_nonneg _, ?_⟩
  intro L _ ω hω E
  have h0 : ∀ e, 0 ≤ ω e := fun e => (hω e).1
  have h1 : ∀ e, ω e ≤ 1 := fun e => (hω e).2
  have hC1 : (1 : ℝ) ≤ ((2 ^ Fintype.card (Finset ι) *
      (2 ^ (Fintype.card (Finset ι) * m)) ^ Fintype.card (Finset ι) : ℕ) : ℝ) := by
    have : 1 ≤ 2 ^ Fintype.card (Finset ι) *
        (2 ^ (Fintype.card (Finset ι) * m)) ^ Fintype.card (Finset ι) :=
      Nat.one_le_iff_ne_zero.2 (by positivity)
    exact_mod_cast this
  by_cases hE : E.card ≤ 1
  · unfold sgqHull
    rw [if_pos hE]
    have hB : sgwBlock ω (Fintype.card (Finset ι) * m) E = 1 := by
      unfold sgwBlock sgwAn
      rw [if_pos (by rw [Finset.card_map]; exact hE)]
    rw [hB, mul_one]
    exact hC1
  · have hE2 : 2 ≤ E.card := by omega
    unfold sgqHull
    rw [if_neg hE]
    have hsplit : ∀ p : Finset (Finset ι) × (Finset ι → Finset (Sym2 (ι ⊕ L))),
        sgw5H ω m E p = ∑ G : Finset (Sym2 (ι ⊕ L)),
          (if sgw5Valid (L := L) m E p ∧ Finset.univ.biUnion p.2 = G then ∏ e ∈ G, ω e else 0) := by
      intro p
      unfold sgw5H
      by_cases hv : sgw5Valid (L := L) m E p
      · simp [hv, Finset.sum_ite_eq]
      · simp [hv]
    have step : ∀ G : Finset (Sym2 (ι ⊕ L)),
        ∑ p : Finset (Finset ι) × (Finset ι → Finset (Sym2 (ι ⊕ L))),
          (if sgw5Valid (L := L) m E p ∧ Finset.univ.biUnion p.2 = G then ∏ e ∈ G, ω e else 0) ≤
        (if G.card ≤ Fintype.card (Finset ι) * m ∧ SgwConn G ∧
            (E.map (Function.Embedding.inl : ι ↪ ι ⊕ L)) ⊆ sgwVerts G then
          ((2 ^ Fintype.card (Finset ι) * (2 ^ (Fintype.card (Finset ι) * m)) ^
            Fintype.card (Finset ι) : ℕ) : ℝ) * ∏ e ∈ G, ω e else 0) := by
      intro G
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      by_cases hG : G.card ≤ Fintype.card (Finset ι) * m ∧ SgwConn G ∧
          (E.map (Function.Embedding.inl : ι ↪ ι ⊕ L)) ⊆ sgwVerts G
      · rw [if_pos hG]
        have hcnt := sgw5_count (L := L) m (Fintype.card (Finset ι) * m) E G hG.1
        have hcnt' := (Nat.cast_le (α := ℝ)).2 hcnt
        exact mul_le_mul_of_nonneg_right hcnt' (Finset.prod_nonneg fun e _ => h0 e)
      · rw [if_neg hG]
        have hempty : (Finset.univ.filter fun p : Finset (Finset ι) × (Finset ι → Finset (Sym2 (ι ⊕ L))) =>
            sgw5Valid (L := L) m E p ∧ Finset.univ.biUnion p.2 = G) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro p _ hp
          obtain ⟨hv, hU⟩ := hp
          obtain ⟨h1', h2', h3'⟩ := sgw5_valid_props (L := L) hE2 (le_refl _) hv
          rw [hU] at h1' h2' h3'
          exact hG ⟨h1', h2', h3'⟩
        rw [hempty, Finset.card_empty]
        simp
    calc ∑ 𝓕 : Finset (Finset ι), (if SgqConn 𝓕 ∧ E ⊆ 𝓕.sup id then ∏ F ∈ 𝓕, sgwBlock ω m F else 0)
        ≤ ∑ 𝓕 : Finset (Finset ι), ∑ g, sgw5H ω m E (𝓕, g) :=
          Finset.sum_le_sum (fun 𝓕 _ => sgw5_fam_le h0 h1 m E 𝓕)
      _ = ∑ p, sgw5H ω m E p := (Fintype.sum_prod_type (fun p => sgw5H ω m E p)).symm
      _ = ∑ p : Finset (Finset ι) × (Finset ι → Finset (Sym2 (ι ⊕ L))), ∑ G : Finset (Sym2 (ι ⊕ L)),
          (if sgw5Valid (L := L) m E p ∧ Finset.univ.biUnion p.2 = G then ∏ e ∈ G, ω e else 0) :=
          Finset.sum_congr rfl (fun p _ => hsplit p)
      _ = ∑ G : Finset (Sym2 (ι ⊕ L)), ∑ p : Finset (Finset ι) × (Finset ι → Finset (Sym2 (ι ⊕ L))),
          (if sgw5Valid (L := L) m E p ∧ Finset.univ.biUnion p.2 = G then ∏ e ∈ G, ω e else 0) :=
          Finset.sum_comm
      _ ≤ ∑ G : Finset (Sym2 (ι ⊕ L)), (if G.card ≤ Fintype.card (Finset ι) * m ∧ SgwConn G ∧
            (E.map (Function.Embedding.inl : ι ↪ ι ⊕ L)) ⊆ sgwVerts G then
          ((2 ^ Fintype.card (Finset ι) * (2 ^ (Fintype.card (Finset ι) * m)) ^
            Fintype.card (Finset ι) : ℕ) : ℝ) * ∏ e ∈ G, ω e else 0) :=
          Finset.sum_le_sum (fun G _ => step G)
      _ = ((2 ^ Fintype.card (Finset ι) * (2 ^ (Fintype.card (Finset ι) * m)) ^
            Fintype.card (Finset ι) : ℕ) : ℝ) * sgwAn ω (Fintype.card (Finset ι) * m)
            (E.map (Function.Embedding.inl : ι ↪ ι ⊕ L)) := by
          unfold sgwAn
          rw [if_neg (by rw [Finset.card_map]; omega), Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro G _
          split_ifs <;> simp
      _ = _ := rfl

end RieszChaos.ProofsB
