module
public import ChaosF.Section6.Proofs.CurrentColourEdges
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical

/-- Measurability of the receiver list, using finite degree counts. -/
theorem current_red_edges_meas {α : Type*} [MeasurableSpace α] {N : ℕ}
    (red : Finset (Fin N)) (adj hit : α→α→Prop) (fast : α→Prop) (m : ℕ)
    (hA : MeasurableSet {p : α×α | adj p.1 p.2})
    (hH : MeasurableSet {p : α×α | hit p.1 p.2})
    (hf : MeasurableSet {x : α | fast x}) (a : Fin N×Fin N) :
    MeasurableSet {Z : Fin N→α | a∈currentRedEdges Z red adj hit fast m} := by
  have hadj (i j : Fin N) : MeasurableSet {Z : Fin N→α | adj (Z i) (Z j)} := by
    change MeasurableSet ((fun Z : Fin N→α=>(Z i,Z j)) ⁻¹' {p | adj p.1 p.2})
    exact ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) hA
  have hhit (i j : Fin N) : MeasurableSet {Z : Fin N→α | hit (Z i) (Z j)} := by
    change MeasurableSet ((fun Z : Fin N→α=>(Z i,Z j)) ⁻¹' {p | hit p.1 p.2})
    exact ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) hH
  have hdeg (i : Fin N) : Measurable (fun Z : Fin N→α=>(currentRedNeighbours Z red adj i).card) := by
    have he : (fun Z : Fin N→α=>(currentRedNeighbours Z red adj i).card)=
        fun Z=>∑ j∈red,if j≠i ∧ adj (Z i) (Z j) then (1:ℕ) else 0 := by
      funext Z
      unfold currentRedNeighbours
      rw [card_eq_sum_ones,sum_filter]
    rw [he]
    apply Finset.measurable_sum
    intro j _
    exact Measurable.ite (show MeasurableSet {Z : Fin N→α | j≠i ∧ adj (Z i) (Z j)} from (MeasurableSet.const _).inter (hadj i j)) measurable_const measurable_const
  have hdeg' (i : Fin N) : MeasurableSet {Z : Fin N→α | (currentRedNeighbours Z red adj i).card≤ m} :=
    measurableSet_le (hdeg i) measurable_const
  have hfast (i : Fin N) : MeasurableSet {Z : Fin N→α | fast (Z i)} := measurable_pi_apply i hf
  have he : {Z : Fin N→α | a∈currentRedEdges Z red adj hit fast m} =
      {Z : Fin N→α | a∈red.product red ∧ a.1≠a.2} ∩
      {Z | adj (Z a.1) (Z a.2)} ∩ {Z | hit (Z a.1) (Z a.2)} ∩
      {Z | fast (Z a.1)} ∩ {Z | fast (Z a.2)} ∩
      {Z | (currentRedNeighbours Z red adj a.1).card≤ m} ∩
      {Z | (currentRedNeighbours Z red adj a.2).card≤ m} := by
    ext Z; simp [currentRedEdges, and_assoc, and_left_comm, and_comm]
  rw [he]
  exact ((((((MeasurableSet.const _).inter (hadj _ _)).inter (hhit _ _)).inter (hfast _)).inter (hfast _)).inter (hdeg' _)).inter (hdeg' _)

end ChaosF.Proofs
