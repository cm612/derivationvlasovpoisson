module

public import ChaosF.Final.Proofs.TrjStep

/-! # Part F, `trj_small`: the regular decomposition of a step (brief item (3)(a); prefix `trj_`)

Deterministic. `trj_reg_split` turns the bound `(regComp Z i).card ≤ m₁` for the labels outside an
exceptional set `Ex` into the decomposition `hdec` of the pair count: two labels outside `J` within
`r ≤ d` are adjacent in the regular graph, hence have the same regular component, hence are both in
`X` or both in `Y`; a label of `Y` has at most `m₁` partners in `Y`.

`trj_step_count_M` is `trj_step_count` with two numbers: `m₁` for the list `S₀` (from `InnerLists`)
and `M` for the list bound and for `Y`, so that the bounds of the two sources need not coincide. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical

/-- Two labels outside `J` within `r ≤ d` at some time of the step are adjacent in the contact graph. -/
theorem trj_graphAdj {N : ℕ} (I : ChaosF.Step N) (Z : ℝ → ChaosF.Config N) {r : ℝ} (hrd : r ≤ I.d)
    {i i' : Fin N} (hp : trjPairRel Z I.a I.b r i i') : (I.graph Z).Adj i i' := by
  obtain ⟨hne, u, hu, hd⟩ := hp
  unfold ChaosF.Step.graph
  rw [SimpleGraph.fromRel_adj]
  exact ⟨hne, Or.inl ⟨u, hu, hd.trans hrd⟩⟩

/-- Adjacent labels outside `J` are adjacent in the regular graph. -/
theorem trj_regAdj {N : ℕ} (I : ChaosF.Step N) (Z : ℝ → ChaosF.Config N) {r : ℝ} (hrd : r ≤ I.d)
    {i i' : Fin N} (hi : i ∉ I.J) (hi' : i' ∉ I.J) (hp : trjPairRel Z I.a I.b r i i') :
    (I.regGraph Z).Adj i i' := by
  have hg := trj_graphAdj I Z hrd hp
  unfold ChaosF.Step.regGraph
  rw [SimpleGraph.fromRel_adj]
  exact ⟨hp.1, Or.inl ⟨hi, hi', hg⟩⟩

/-- Adjacent labels outside `J` have the same regular component. -/
theorem trj_regComp_eq {N : ℕ} (I : ChaosF.Step N) (Z : ℝ → ChaosF.Config N) {i i' : Fin N}
    (hreg : (I.regGraph Z).Adj i i') : I.regComp Z i = I.regComp Z i' := by
  unfold ChaosF.Step.regComp
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => hreg.symm.reachable.trans h, fun h => hreg.reachable.trans h⟩

/-- The regular decomposition of a step: a set `Ex` of exceptional labels bounds the labels outside
`J` whose regular component is large; the labels outside `Ex` and `J` have components of size `≤ m₁`. -/
theorem trj_reg_split {N : ℕ} (I : ChaosF.Step N) (Z : ℝ → ChaosF.Config N) (r : ℝ) (hrd : r ≤ I.d)
    (m₁ : ℕ) (Ex : Finset (Fin N)) (hEx : ∀ i, i ∉ I.J → i ∉ Ex → (I.regComp Z i).card ≤ m₁) :
    ∃ X Y : Finset (Fin N), X.card ≤ Ex.card ∧
      (∀ i i' : Fin N, i ≠ i' → trjPairRel Z I.a I.b r i i' →
        i ∈ I.J ∨ i' ∈ I.J ∨ (i ∈ X ∧ i' ∈ X) ∨ (i ∈ Y ∧ i' ∈ Y)) ∧
      (∀ i ∈ Y, (Y.filter fun i' => i' ≠ i ∧ trjPairRel Z I.a I.b r i i').card ≤ m₁) := by
  refine ⟨Finset.univ.filter (fun i => i ∉ I.J ∧ m₁ < (I.regComp Z i).card),
    Finset.univ.filter (fun i => i ∉ I.J ∧ (I.regComp Z i).card ≤ m₁), ?_, ?_, ?_⟩
  · apply Finset.card_le_card
    intro i hi
    obtain ⟨-, hiJ, hic⟩ := Finset.mem_filter.1 hi
    by_contra hn
    have := hEx i hiJ hn
    omega
  · intro i i' hne hp
    by_cases hi : i ∈ I.J
    · exact Or.inl hi
    by_cases hi' : i' ∈ I.J
    · exact Or.inr (Or.inl hi')
    have heq := trj_regComp_eq I Z (trj_regAdj I Z hrd hi hi' hp)
    by_cases hc : m₁ < (I.regComp Z i).card
    · have hc' : m₁ < (I.regComp Z i').card := by rw [← heq]; exact hc
      exact Or.inr (Or.inr (Or.inl ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hi, hc⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hi', hc'⟩⟩))
    · have hc0 : (I.regComp Z i).card ≤ m₁ := not_lt.1 hc
      have hc0' : (I.regComp Z i').card ≤ m₁ := by rw [← heq]; exact hc0
      exact Or.inr (Or.inr (Or.inr ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hi, hc0⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hi', hc0'⟩⟩))
  · intro i hi
    have hi2 := (Finset.mem_filter.1 hi).2
    refine le_trans (Finset.card_le_card ?_) hi2.2
    intro i' hi'
    obtain ⟨hY', -, hp⟩ := Finset.mem_filter.1 hi'
    have hi'J := (Finset.mem_filter.1 hY').2.1
    unfold ChaosF.Step.regComp
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (trj_regAdj I Z hrd hi2.1 hi'J hp).reachable⟩

/-- `trj_step_count` with the list bound `M` and the decomposition bound `M`, the list `S₀` being
an `IsList` of its own (its `relative` bound from `hL`). -/
theorem trj_step_count_M (E : Env) {N : ℕ} (χ : ℝ → ℝ) (I : ChaosF.Step N) (Z : ℝ → ChaosF.Config N)
    (Λ : ℝ) (m₁ M : ℕ) (S₀ S : Finset (Fin N))
    (hL : ChaosF.S4.InnerLists I E χ Z Λ m₁ S₀ S) (hS : I.IsList Z Λ M S₀) (r : ℝ) (α : ℕ) (B : ℝ)
    (hεr : E.ε N ≤ r) (hαr : r ≤ E.ε N * 2 ^ α) (hrd : r ≤ I.d)
    (hδ : Λ * powScale (-20700) N ≤ 1 / 2)
    (hvisα : ∃ O : Finset (Fin N), (O.card : ℝ) ≤ B ∧ ∀ i j : Fin N, i ≠ j →
      (∃ u ∈ Icc I.a I.b, ‖(I.path E false u (Z (I.from' false) i)).1 -
        (I.path E false u (Z (I.from' false) j)).1‖ ≤ 2 * (E.ε N * 2 ^ α)) → i ∈ O ∨ j ∈ O)
    (X Y : Finset (Fin N))
    (hdec : (∀ i i' : Fin N, i ≠ i' → trjPairRel Z I.a I.b r i i' → i ∉ S₀ →
        i ∈ I.J ∨ i' ∈ I.J ∨ (i ∈ X ∧ i' ∈ X) ∨ (i ∈ Y ∧ i' ∈ Y)) ∧
      (∀ i ∈ Y, (Y.filter fun i' => i' ≠ i ∧ trjPairRel Z I.a I.b r i i').card ≤ M)) :
    ∃ O : Finset (Fin N), (O.card : ℝ) ≤ B ∧
      trjPairCount Z I.a I.b r ≤
        2 * M * O.card + 2 * I.J.card * S₀ᶜ.card + X.card ^ 2 + M * S₀ᶜ.card := by
  obtain ⟨hpairD, hYd⟩ := hdec
  obtain ⟨O, hOB, hOP⟩ := hvisα
  have hclosed : ∀ i ∈ S₀, ∀ i', trjPairRel Z I.a I.b r i i' → i' ∈ S₀ := by
    intro i hi i' hp
    obtain ⟨-, u, hu, hd⟩ := hp
    exact ChaosF.Proofs.trj_count_closed I Z Λ M S₀ hS i i' hi r hrd ⟨u, hu, hd⟩
  have hdeg : ∀ i ∈ S₀, (S₀.filter fun i' => i' ≠ i ∧ trjPairRel Z I.a I.b r i i').card ≤ M := by
    intro i hi
    refine le_trans (Finset.card_le_card ?_) (hS.bounded i hi)
    intro i' hi'
    rw [Finset.mem_filter] at hi'
    exact trj_reach_of_pair I Z r hrd i i' hi'.2.2
  have hOpair : ∀ i ∈ S₀, ∀ i' ∈ S₀, i ≠ i' → trjPairRel Z I.a I.b r i i' → i ∈ O ∨ i' ∈ O := by
    intro i hi i' hi' hne hp
    obtain ⟨-, u, hu, hd⟩ := hp
    have hx2 : ‖(I.ref E Z false u i).1 - (I.ref E Z false u i').1‖ ≤ 2 * r := by
      have hrel := hL.relative false i hi i' hi' hne u hu
      have htri := norm_sub_le ((Z u i).1 - (Z u i').1)
        (((Z u i).1 - (Z u i').1) - ((I.ref E Z false u i).1 - (I.ref E Z false u i').1))
      rw [sub_sub_cancel] at htri
      set x := ‖(I.ref E Z false u i).1 - (I.ref E Z false u i').1‖ with hxdef
      have hx0 : 0 ≤ x := norm_nonneg _
      rcases le_total x (E.ε N) with h | h
      · linarith
      · rw [max_eq_right h] at hrel
        have hm := mul_nonneg (sub_nonneg.2 hδ) hx0
        nlinarith [hrel, htri, hd, hm]
    have h2r : 2 * r ≤ 2 * (E.ε N * 2 ^ α) := by linarith
    have hvis : ∃ u ∈ Icc I.a I.b, ‖(I.path E false u (Z (I.from' false) i)).1 -
        (I.path E false u (Z (I.from' false) i')).1‖ ≤ 2 * (E.ε N * 2 ^ α) :=
      ⟨u, hu, le_trans hx2 h2r⟩
    exact hOP i i' hne hvis
  exact ⟨O, hOB, trj_count_step Z I.a I.b r S₀ O I.J X Y M hclosed hdeg hOpair hpairD hYd⟩

end ChaosF.Proofs
