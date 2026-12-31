module

public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # The exponent of the price: singletons and larger parts add up to the number of labels -/

@[expose] public section
namespace RieszChaos.ProofsB
open Finset

/-- The singleton parts and the parts with at least two elements together count every label. -/
theorem sgmc3_part_exp {ι : Type} [Fintype ι] [DecidableEq ι]
    (Q : Finpartition (Finset.univ : Finset ι)) :
    (Q.parts.filter fun E => E.card = 1).card +
      ∑ E ∈ Q.parts.filter (fun E => 2 ≤ E.card), E.card = Fintype.card ι := by
  have hsum : ∑ E ∈ Q.parts, E.card = Fintype.card ι := by
    rw [Q.sum_card_parts, Finset.card_univ]
  rw [← Finset.sum_filter_add_sum_filter_not Q.parts (fun E => E.card = 1)] at hsum
  have hone : ∑ E ∈ Q.parts.filter (fun E => E.card = 1), E.card =
      (Q.parts.filter fun E => E.card = 1).card := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl fun E hE => (Finset.mem_filter.1 hE).2
  have hrest : Q.parts.filter (fun E => ¬ E.card = 1) = Q.parts.filter (fun E => 2 ≤ E.card) := by
    refine Finset.filter_congr fun E hE => ?_
    have hne : E ≠ ⊥ := Q.ne_bot hE
    have hne' : E ≠ ∅ := by rwa [Finset.bot_eq_empty] at hne
    have hpos : 0 < E.card := Finset.card_pos.2 (Finset.ne_empty_iff_nonempty.1 hne')
    omega
  rw [hone, hrest] at hsum
  exact hsum

end RieszChaos.ProofsB
