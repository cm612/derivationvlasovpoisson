module

public import ChaosF.Section7.RestartDefs

/-! # Job MKt, point (G): degrees and removal of a label

Elementary facts used by the clauses `fourth` and `third` (`MktFourth`, `MktThird`):
* `pr`, `pu`, `pb`, `near`, `Ne`, `bn` are symmetric in the two labels;
* for a frozen list `S₀` with degree bound `Λ`, every label has at most `Λ` partners `i ∈ S₀` with `Ne i l`;
* removal: a set `O` of labels is enlarged to `O'` with `|O'| ≤ (1+Λ)|O|` such that a pair `Ne i l` with `i ∉ O'`
  has `l ∉ O`.
-/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory Classical S7 S6

/-- The relative position distance `pr` is symmetric. -/
theorem mkt_pr_comm {N : ℕ} (I : Step N) (E : Env) (back : Bool) (z z' : Phase) :
    I.pr E back z z' = I.pr E back z' z := by
  unfold Step.pr
  have h : ∀ u, ‖(I.path E back u z).1 - (I.path E back u z').1‖ =
      ‖(I.path E back u z').1 - (I.path E back u z).1‖ := fun u => norm_sub_rev _ _
  simp only [h]

/-- The relative speed scale `pu` is symmetric. -/
theorem mkt_pu_comm {N : ℕ} (I : Step N) (E : Env) (back : Bool) (z z' : Phase) :
    I.pu E back z z' = I.pu E back z' z := by
  unfold Step.pu
  rw [mkt_pr_comm I E back z z', norm_sub_rev z.2 z'.2]

/-- The weight `pb` is symmetric. -/
theorem mkt_pb_comm {N : ℕ} (I : Step N) (E : Env) (back : Bool) (z z' : Phase) :
    I.pb E back z z' = I.pb E back z' z := by
  unfold Step.pb
  rw [mkt_pr_comm I E back z z', mkt_pu_comm I E back z z']

/-- The near relation is symmetric. -/
theorem mkt_near_comm {N : ℕ} (I : Step N) (E : Env) (back : Bool) (z z' : Phase) :
    I.near E back z z' ↔ I.near E back z' z := by
  unfold Step.near
  rw [mkt_pr_comm I E back z z']

/-- The relation `Ne` of the frozen list is symmetric. -/
theorem mkt_Ne_comm {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N) (S₀ : Finset (Fin N))
    (i l : Fin N) : S7.Ne F L back Z S₀ i l → S7.Ne F L back Z S₀ l i := by
  intro h
  unfold S7.Ne at h ⊢
  exact ⟨h.2.1, h.1, h.2.2.1.symm, (mkt_near_comm L.I F.E back (Z i) (Z l)).1 h.2.2.2⟩

/-- The weights `bn` are symmetric. -/
theorem mkt_bn_comm {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N) (S₀ : Finset (Fin N))
    (i l : Fin N) : S7.bn F L back Z S₀ i l = S7.bn F L back Z S₀ l i := by
  unfold S7.bn
  by_cases h : S7.Ne F L back Z S₀ i l
  · rw [if_pos h, if_pos (mkt_Ne_comm F L back Z S₀ i l h), mkt_pb_comm L.I F.E back (Z i) (Z l)]
  · rw [if_neg h, if_neg (fun h' => h (mkt_Ne_comm F L back Z S₀ l i h'))]

/-- The degree hypothesis of `Prices`, read at the label `l` for its partners `i`. -/
theorem mkt_ne_card_le {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N) (S₀ : Finset (Fin N))
    (Λ : ℝ) (hdeg : ∀ l ∈ S₀, (((S₀.erase l).filter fun i => L.I.near F.E back (Z l) (Z i)).card : ℝ) ≤ Λ)
    (l : Fin N) (hl : l ∈ S₀) :
    ((S₀.filter fun i => S7.Ne F L back Z S₀ i l).card : ℝ) ≤ Λ := by
  have hset : S₀.filter (fun i => S7.Ne F L back Z S₀ i l) =
      (S₀.erase l).filter (fun i => L.I.near F.E back (Z l) (Z i)) := by
    ext i
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_erase]
    unfold S7.Ne
    constructor
    · rintro ⟨hi, _, _, hne, hnr⟩
      exact ⟨⟨hne, hi⟩, (mkt_near_comm L.I F.E back (Z i) (Z l)).1 hnr⟩
    · rintro ⟨⟨hne, hi⟩, hnr⟩
      exact ⟨hi, hi, hl, hne, (mkt_near_comm L.I F.E back (Z i) (Z l)).2 hnr⟩
  rw [hset]
  exact hdeg l hl

/-- Removal: the labels of `O` together with their `Ne`-partners in `S₀` form a set `O'` of size `≤ (1+Λ)|O|`,
and a pair `Ne i l` with `i ∉ O'` has `l ∉ O`. -/
theorem mkt_removal {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N) (S₀ O : Finset (Fin N))
    (Λ : ℝ) (hΛ : 0 ≤ Λ)
    (hdeg : ∀ l ∈ S₀, (((S₀.erase l).filter fun i => L.I.near F.E back (Z l) (Z i)).card : ℝ) ≤ Λ) :
    ∃ O' : Finset (Fin N), (O'.card : ℝ) ≤ (1 + Λ) * O.card ∧
      ∀ i l, S7.Ne F L back Z S₀ i l → i ∉ O' → l ∉ O := by
  classical
  let X : Finset (Fin N) := S₀.filter fun i => ∃ l ∈ O, S7.Ne F L back Z S₀ i l
  refine ⟨O ∪ X, ?_, ?_⟩
  · have hsub : X ⊆ O.biUnion (fun l => S₀.filter fun i => S7.Ne F L back Z S₀ i l) := by
      intro i hi
      obtain ⟨hi0, l, hlO, hne⟩ := Finset.mem_filter.1 hi
      exact Finset.mem_biUnion.2 ⟨l, hlO, Finset.mem_filter.2 ⟨hi0, hne⟩⟩
    have hb : ∀ l ∈ O, ((S₀.filter fun i => S7.Ne F L back Z S₀ i l).card : ℝ) ≤ Λ := by
      intro l hlO
      by_cases hl : l ∈ S₀
      · exact mkt_ne_card_le F L back Z S₀ Λ hdeg l hl
      · have : S₀.filter (fun i => S7.Ne F L back Z S₀ i l) = ∅ := by
          apply Finset.filter_false_of_mem
          intro i _ hne
          exact hl hne.2.1
        rw [this]
        simp [hΛ]
    have hX : (X.card : ℝ) ≤ O.card * Λ := by
      have h1 : X.card ≤ ∑ l ∈ O, (S₀.filter fun i => S7.Ne F L back Z S₀ i l).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      have h2 : ((∑ l ∈ O, (S₀.filter fun i => S7.Ne F L back Z S₀ i l).card : ℕ) : ℝ) ≤
          ∑ l ∈ O, Λ := by
        rw [Nat.cast_sum]
        exact Finset.sum_le_sum hb
      have h3 : (X.card : ℝ) ≤ ∑ l ∈ O, Λ := (Nat.cast_le.2 h1).trans h2
      rw [Finset.sum_const, nsmul_eq_mul] at h3
      linarith
    have hU : ((O ∪ X).card : ℝ) ≤ (O.card : ℝ) + X.card := by
      have := Finset.card_union_le O X
      exact_mod_cast this
    nlinarith
  · intro i l hne hi hlO
    apply hi
    apply Finset.mem_union_right
    exact Finset.mem_filter.2 ⟨hne.1, l, hlO, hne⟩

end ChaosF.Proofs
