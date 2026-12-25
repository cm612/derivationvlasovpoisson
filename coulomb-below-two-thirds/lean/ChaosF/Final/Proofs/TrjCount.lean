module

public import ChaosF.Final.Proofs.TrjDefs

/-! # Part F, `trj_small`: deterministic pair counting (brief item (3), (b)-(c) of the counting; prefix `trj_`)

Pure finite combinatorics, no probability:
* `trj_count_list` (B1): pairs inside a list `S₀` with one endpoint in a set `O` of visited labels;
* `trj_count_rest` (B2): pairs not inside `S₀`, split by the exceptional sets `J`, `X`, `Y`;
* `trj_count_step` (B3): the sum for `trjPairCount`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical

/-- Fibre bound: a finset of pairs whose first coordinate lies in `Q`, with at most `m` pairs over
each point of `Q`, has at most `m * |Q|` elements. -/
theorem trj_card_fst_le {N : ℕ} (T : Finset (Fin N × Fin N)) (Q : Finset (Fin N)) (m : ℕ)
    (hT : ∀ p ∈ T, p.1 ∈ Q) (hfib : ∀ a ∈ Q, (T.filter fun p => p.1 = a).card ≤ m) :
    T.card ≤ m * Q.card := by
  rw [Finset.card_eq_sum_card_fiberwise hT, mul_comm]
  calc ∑ a ∈ Q, (T.filter fun p => p.1 = a).card ≤ ∑ _a ∈ Q, m := Finset.sum_le_sum hfib
    _ = Q.card * m := by rw [Finset.sum_const, smul_eq_mul]

/-- (B1) Pairs of a list `S₀` (degree at most `m₁` inside `S₀`) with one endpoint in `O`:
at most `m₁ |O|` of them. -/
theorem trj_count_list {N : ℕ} (S₀ O : Finset (Fin N)) (P : Fin N → Fin N → Prop)
    (hsymm : ∀ i i', P i i' → P i' i) (m₁ : ℕ)
    (hdeg : ∀ i ∈ S₀, (S₀.filter fun i' => i' ≠ i ∧ P i i').card ≤ m₁)
    (hO : ∀ i ∈ S₀, ∀ i' ∈ S₀, i ≠ i' → P i i' → i ∈ O ∨ i' ∈ O) :
    (Finset.univ.filter fun p : Fin N × Fin N => p.1 < p.2 ∧ p.1 ∈ S₀ ∧ p.2 ∈ S₀ ∧ P p.1 p.2).card
      ≤ m₁ * O.card := by
  set O' := O.filter (fun o => o ∈ S₀) with hO'
  have hsub : (Finset.univ.filter fun p : Fin N × Fin N =>
      p.1 < p.2 ∧ p.1 ∈ S₀ ∧ p.2 ∈ S₀ ∧ P p.1 p.2) ⊆
      O'.biUnion fun o => (S₀.filter fun x => x ≠ o ∧ P o x).image fun x => (min o x, max o x) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨hlt, h1, h2, hP⟩ := hp
    rw [Finset.mem_biUnion]
    rcases hO p.1 h1 p.2 h2 hlt.ne hP with ho | ho
    · refine ⟨p.1, ?_, ?_⟩
      · rw [hO', Finset.mem_filter]; exact ⟨ho, h1⟩
      · rw [Finset.mem_image]
        refine ⟨p.2, ?_, Prod.ext (min_eq_left hlt.le) (max_eq_right hlt.le)⟩
        rw [Finset.mem_filter]; exact ⟨h2, hlt.ne', hP⟩
    · refine ⟨p.2, ?_, ?_⟩
      · rw [hO', Finset.mem_filter]; exact ⟨ho, h2⟩
      · rw [Finset.mem_image]
        refine ⟨p.1, ?_, Prod.ext (min_eq_right hlt.le) (max_eq_left hlt.le)⟩
        rw [Finset.mem_filter]; exact ⟨h1, hlt.ne, hsymm _ _ hP⟩
  calc _ ≤ (O'.biUnion fun o => (S₀.filter fun x => x ≠ o ∧ P o x).image
        fun x => (min o x, max o x)).card := Finset.card_le_card hsub
    _ ≤ ∑ o ∈ O', ((S₀.filter fun x => x ≠ o ∧ P o x).image
        fun x => (min o x, max o x)).card := Finset.card_biUnion_le
    _ ≤ ∑ _o ∈ O', m₁ := by
        apply Finset.sum_le_sum
        intro o ho
        exact (Finset.card_image_le).trans (hdeg o (Finset.mem_filter.1 ho).2)
    _ = m₁ * O'.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ m₁ * O.card := Nat.mul_le_mul_left m₁ (Finset.card_filter_le _ _)

/-- (B2) Pairs not inside `S₀` (with `S₀` closed under `P`): each is met by `J`, or lies in `X × X`,
or in `Y × Y`, where each `i ∈ Y` has at most `m₁` partners in `Y`. At most
`2 |J| |S₀ᶜ| + |X|² + m₁ |S₀ᶜ|` of them. -/
theorem trj_count_rest {N : ℕ} (S₀ J X Y : Finset (Fin N)) (P : Fin N → Fin N → Prop)
    (hsymm : ∀ i i', P i i' → P i' i) (hclosed : ∀ i ∈ S₀, ∀ i', P i i' → i' ∈ S₀) (m₁ : ℕ)
    (hpair : ∀ i i', i ≠ i' → P i i' → i ∉ S₀ → i ∈ J ∨ i' ∈ J ∨ (i ∈ X ∧ i' ∈ X) ∨ (i ∈ Y ∧ i' ∈ Y))
    (hY : ∀ i ∈ Y, (Y.filter fun i' => i' ≠ i ∧ P i i').card ≤ m₁) :
    (Finset.univ.filter fun p : Fin N × Fin N => p.1 < p.2 ∧ P p.1 p.2 ∧ ¬(p.1 ∈ S₀ ∧ p.2 ∈ S₀)).card
      ≤ 2 * J.card * S₀ᶜ.card + X.card ^ 2 + m₁ * S₀ᶜ.card := by
  set A := Finset.univ.filter fun p : Fin N × Fin N => p.1 < p.2 ∧ P p.1 p.2 ∧ ¬(p.1 ∈ S₀ ∧ p.2 ∈ S₀)
    with hA
  set Sc := S₀ᶜ with hSc
  have hout : ∀ p ∈ A, p.1 ∉ S₀ ∧ p.2 ∉ S₀ := by
    intro p hp
    rw [hA, Finset.mem_filter] at hp
    obtain ⟨_, hlt, hP, hnot⟩ := hp
    by_cases h1 : p.1 ∈ S₀
    · exact (hnot ⟨h1, hclosed _ h1 _ hP⟩).elim
    · exact ⟨h1, fun h2 => h1 (hclosed _ h2 _ (hsymm _ _ hP))⟩
  set AY := A.filter fun p => p.1 ∈ Y ∧ p.2 ∈ Y with hAY
  have hcov : A ⊆ ((J ×ˢ Sc ∪ Sc ×ˢ J) ∪ X ×ˢ X) ∪ AY := by
    intro p hp
    have hp' := hp
    rw [hA, Finset.mem_filter] at hp'
    obtain ⟨_, hlt, hP, _⟩ := hp'
    obtain ⟨h1, h2⟩ := hout p hp
    rcases hpair p.1 p.2 hlt.ne hP h1 with hJ | hJ | ⟨hX1, hX2⟩ | ⟨hY1, hY2⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_product.2 ⟨hJ, by rw [hSc, Finset.mem_compl]; exact h2⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_product.2 ⟨by rw [hSc, Finset.mem_compl]; exact h1, hJ⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_product.2 ⟨hX1, hX2⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hp, hY1, hY2⟩)
  have hAYc : AY.card ≤ m₁ * Sc.card := by
    have h := trj_card_fst_le AY (Sc.filter fun i => i ∈ Y) m₁ ?_ ?_
    · exact h.trans (Nat.mul_le_mul_left m₁ (Finset.card_filter_le _ _))
    · intro p hp
      rw [hAY, Finset.mem_filter] at hp
      rw [Finset.mem_filter]
      refine ⟨?_, hp.2.1⟩
      rw [hSc, Finset.mem_compl]
      exact (hout p hp.1).1
    · intro a ha
      rw [Finset.mem_filter] at ha
      have hsub : AY.filter (fun p => p.1 = a) ⊆
          ((Y.filter fun i' => i' ≠ a ∧ P a i').image fun i' => (a, i')) := by
        intro p hp
        rw [Finset.mem_filter, hAY, Finset.mem_filter, hA, Finset.mem_filter] at hp
        obtain ⟨⟨⟨_, hlt, hP, _⟩, _, hY2⟩, hpa⟩ := hp
        rw [Finset.mem_image]
        refine ⟨p.2, Finset.mem_filter.2 ⟨hY2, by rw [← hpa]; exact hlt.ne', ?_⟩, ?_⟩
        · rw [← hpa]; exact hP
        · rw [← hpa]
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (hY a ha.2))
  have hJ : (J ×ˢ Sc ∪ Sc ×ˢ J).card ≤ J.card * Sc.card + Sc.card * J.card := by
    have := Finset.card_union_le (J ×ˢ Sc) (Sc ×ˢ J)
    rw [Finset.card_product, Finset.card_product] at this
    exact this
  have hX : (X ×ˢ X).card = X.card * X.card := Finset.card_product _ _
  have c1 := Finset.card_union_le (J ×ˢ Sc ∪ Sc ×ˢ J) (X ×ˢ X)
  have c2 := Finset.card_union_le ((J ×ˢ Sc ∪ Sc ×ˢ J) ∪ X ×ˢ X) AY
  have hsum := (Finset.card_le_card hcov).trans c2
  rw [sq]
  nlinarith [hsum, c1, hJ, hX, hAYc]

/-- (B3) The pair count `trjPairCount` of a step, for the relation `P i i' := i ≠ i' ∧ some time of
`[a,b]` at which the positions are within `r`. -/
noncomputable def trjPairRel {N : ℕ} (Z : ℝ → ChaosF.Config N) (a b r : ℝ) (i i' : Fin N) : Prop :=
  i ≠ i' ∧ ∃ u ∈ Icc a b, ‖(Z u i).1 - (Z u i').1‖ ≤ r

theorem trj_count_step {N : ℕ} (Z : ℝ → ChaosF.Config N) (a b r : ℝ)
    (S₀ O J X Y : Finset (Fin N)) (m₁ : ℕ)
    (hclosed : ∀ i ∈ S₀, ∀ i', trjPairRel Z a b r i i' → i' ∈ S₀)
    (hdeg : ∀ i ∈ S₀, (S₀.filter fun i' => i' ≠ i ∧ trjPairRel Z a b r i i').card ≤ m₁)
    (hO : ∀ i ∈ S₀, ∀ i' ∈ S₀, i ≠ i' → trjPairRel Z a b r i i' → i ∈ O ∨ i' ∈ O)
    (hpair : ∀ i i', i ≠ i' → trjPairRel Z a b r i i' → i ∉ S₀ →
      i ∈ J ∨ i' ∈ J ∨ (i ∈ X ∧ i' ∈ X) ∨ (i ∈ Y ∧ i' ∈ Y))
    (hY : ∀ i ∈ Y, (Y.filter fun i' => i' ≠ i ∧ trjPairRel Z a b r i i').card ≤ m₁) :
    trjPairCount Z a b r ≤ 2 * m₁ * O.card + 2 * J.card * S₀ᶜ.card + X.card ^ 2 + m₁ * S₀ᶜ.card := by
  have hsymm : ∀ i i', trjPairRel Z a b r i i' → trjPairRel Z a b r i' i := by
    rintro i i' ⟨hne, u, hu, hd⟩
    exact ⟨hne.symm, u, hu, by rwa [norm_sub_rev]⟩
  have hset : ((Finset.univ : Finset (Fin N × Fin N)).filter fun p => p.1 < p.2 ∧
      ∃ u ∈ Icc a b, ‖(Z u p.1).1 - (Z u p.2).1‖ ≤ r) =
      Finset.univ.filter fun p : Fin N × Fin N => p.1 < p.2 ∧ trjPairRel Z a b r p.1 p.2 := by
    apply Finset.filter_congr
    intro p _
    exact ⟨fun h => ⟨h.1, ne_of_lt h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  unfold trjPairCount
  rw [hset]
  set T := Finset.univ.filter fun p : Fin N × Fin N => p.1 < p.2 ∧ trjPairRel Z a b r p.1 p.2 with hT
  have hsplit : T ⊆ (Finset.univ.filter fun p : Fin N × Fin N =>
        p.1 < p.2 ∧ p.1 ∈ S₀ ∧ p.2 ∈ S₀ ∧ trjPairRel Z a b r p.1 p.2) ∪
      (Finset.univ.filter fun p : Fin N × Fin N =>
        p.1 < p.2 ∧ trjPairRel Z a b r p.1 p.2 ∧ ¬(p.1 ∈ S₀ ∧ p.2 ∈ S₀)) := by
    intro p hp
    rw [hT, Finset.mem_filter] at hp
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hb : p.1 ∈ S₀ ∧ p.2 ∈ S₀
    · exact Or.inl ⟨Finset.mem_univ _, hp.2.1, hb.1, hb.2, hp.2.2⟩
    · exact Or.inr ⟨Finset.mem_univ _, hp.2.1, hp.2.2, hb⟩
  have h1 := trj_count_list S₀ O (trjPairRel Z a b r) hsymm m₁ hdeg hO
  have h2 := trj_count_rest S₀ J X Y (trjPairRel Z a b r) hsymm hclosed m₁ hpair hY
  have hc := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
  have hm : m₁ * O.card ≤ 2 * m₁ * O.card := by nlinarith
  omega

end ChaosF.Proofs
