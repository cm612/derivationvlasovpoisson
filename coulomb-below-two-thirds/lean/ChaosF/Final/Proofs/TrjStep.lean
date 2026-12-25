module

public import ChaosF.Final.Proofs.TrjCount
public import ChaosF.Final.Proofs.TrjSmallA

/-! # Part F, `trj_small`: one inner step (brief item (3), (a)-(c); prefix `trj_`)

Conditional reduction of the pair count of one inner step to `trj_count_step` (B3).
Proved here from `InnerLists` (`source`, `relative`), the closure of the list (`trj_count_closed`),
and the visit bound for the dyadic scale `r ≤ ε 2^α ≤ 2r` (hypothesis `hvisα`, the output of
`trj_visits` at the labels `Z (from' false)`).

NOT derived here: the decomposition `hdec` of the labels outside the list `S₀` into the exceptional
sets `J` (`I.J`), `X`, and the regular components `Y` of size at most `m₁`. The brief names the
"regular structure in IsContactList", but `IsContactList` (Section4/StepDefs.lean) has no such
structure, so `hdec` is an explicit input here. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical

/-- Two labels within `r ≤ d` at some time of the step are adjacent in the contact graph. -/
theorem trj_reach_of_pair {N : ℕ} (I : ChaosF.Step N) (Z : ℝ → ChaosF.Config N) (r : ℝ)
    (hrd : r ≤ I.d) (i i' : Fin N) (hp : trjPairRel Z I.a I.b r i i') : i' ∈ I.comp Z i := by
  obtain ⟨hne, u, hu, hd⟩ := hp
  have hadj : (I.graph Z).Adj i i' := by
    unfold ChaosF.Step.graph
    rw [SimpleGraph.fromRel_adj]
    exact ⟨hne, Or.inl ⟨u, hu, hd.trans hrd⟩⟩
  unfold ChaosF.Step.comp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact hadj.reachable

/-- The pair count of one inner step, reduced to `trj_count_step`. -/
theorem trj_step_count (E : Env) {N : ℕ} (χ : ℝ → ℝ) (I : ChaosF.Step N) (Z : ℝ → ChaosF.Config N)
    (Λ : ℝ) (m₁ : ℕ) (S₀ S : Finset (Fin N))
    (hL : ChaosF.S4.InnerLists I E χ Z Λ m₁ S₀ S) (r : ℝ) (α : ℕ) (B : ℝ)
    (hεr : E.ε N ≤ r) (hαr : r ≤ E.ε N * 2 ^ α) (hrd : r ≤ I.d)
    (hδ : Λ * powScale (-20700) N ≤ 1 / 2)
    (hvisα : ∃ O : Finset (Fin N), (O.card : ℝ) ≤ B ∧ ∀ i j : Fin N, i ≠ j →
      (∃ u ∈ Icc I.a I.b, ‖(I.path E false u (Z (I.from' false) i)).1 -
        (I.path E false u (Z (I.from' false) j)).1‖ ≤ 2 * (E.ε N * 2 ^ α)) → i ∈ O ∨ j ∈ O)
    (hdec : ∃ X Y : Finset (Fin N),
      (∀ i i' : Fin N, i ≠ i' → trjPairRel Z I.a I.b r i i' → i ∉ S₀ →
        i ∈ I.J ∨ i' ∈ I.J ∨ (i ∈ X ∧ i' ∈ X) ∨ (i ∈ Y ∧ i' ∈ Y)) ∧
      (∀ i ∈ Y, (Y.filter fun i' => i' ≠ i ∧ trjPairRel Z I.a I.b r i i').card ≤ m₁)) :
    ∃ O : Finset (Fin N), (O.card : ℝ) ≤ B ∧ ∃ X : Finset (Fin N),
      trjPairCount Z I.a I.b r ≤
        2 * m₁ * O.card + 2 * I.J.card * S₀ᶜ.card + X.card ^ 2 + m₁ * S₀ᶜ.card := by
  obtain ⟨X, Y, hpairD, hYd⟩ := hdec
  obtain ⟨O, hOB, hOP⟩ := hvisα
  have hS : I.IsList Z Λ m₁ S₀ := hL.source.list
  have hclosed : ∀ i ∈ S₀, ∀ i', trjPairRel Z I.a I.b r i i' → i' ∈ S₀ := by
    intro i hi i' hp
    obtain ⟨-, u, hu, hd⟩ := hp
    exact ChaosF.Proofs.trj_count_closed I Z Λ m₁ S₀ hS i i' hi r hrd ⟨u, hu, hd⟩
  have hdeg : ∀ i ∈ S₀, (S₀.filter fun i' => i' ≠ i ∧ trjPairRel Z I.a I.b r i i').card ≤ m₁ := by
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
  refine ⟨O, hOB, X, ?_⟩
  exact trj_count_step Z I.a I.b r S₀ O I.J X Y m₁ hclosed hdeg hOpair hpairD hYd

end ChaosF.Proofs
