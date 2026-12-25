module

public import ChaosF.Final.Proofs.TrjDefs

/-! # Part F, `trj_small`: deterministic counting (brief item (3), part (a) and (c); prefix `trj_`)

(a): a pair of labels within `d` at some time of the step lies in the same physical component, so the
retained list `S` (a union of components, `IsList.closed`) contains both or neither.
(c), the counting of pairs outside the list, is not started here. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical

/-- (a) Closure: a retained label `i ∈ S` and a label `i'` within distance `r ≤ d` of `i` at some time of the step
are both retained. -/
theorem trj_count_closed {N : ℕ} (I : ChaosF.Step N) (Z : ℝ → ChaosF.Config N) (Λ : ℝ) (m₁ : ℕ)
    (S : Finset (Fin N)) (hS : I.IsList Z Λ m₁ S) (i i' : Fin N) (hi : i ∈ S) (r : ℝ) (hr : r ≤ I.d)
    (hpair : ∃ u ∈ Icc I.a I.b, ‖(Z u i).1 - (Z u i').1‖ ≤ r) : i' ∈ S := by
  by_cases hii : i = i'
  · exact hii ▸ hi
  · obtain ⟨u, hu, hd⟩ := hpair
    have hadj : (I.graph Z).Adj i i' := by
      unfold ChaosF.Step.graph
      rw [SimpleGraph.fromRel_adj]
      exact ⟨hii, Or.inl ⟨u, hu, hd.trans hr⟩⟩
    have hreach : i' ∈ I.comp Z i := by
      unfold ChaosF.Step.comp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hadj.reachable
    exact hS.closed i hi hreach

end ChaosF.Proofs
