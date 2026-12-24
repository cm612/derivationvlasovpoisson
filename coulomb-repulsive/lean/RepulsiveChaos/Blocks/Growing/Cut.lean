module
public import RepulsiveChaos.Blocks.Truncate

/-! Cut index and time monotonicity of a trace, upstream of `Blocks/Endgame`. The truncation lemmas
(`PhysicalBlock.cut`, `blockActive_take`, `blockActive_take_end`, `EntryTraceValid.cut`) are in `Blocks/Truncate.lean`. -/

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open MeasureTheory Set Classical

/-- Consecutive entries have nondecreasing times (from the ordering clause of `EntryTraceValid`). -/
theorem gb_time_mono {N : ℕ} {b : PhysicalBlock N} {es : List (GroupEntry N)} (hes : EntryTraceValid b es) :
    ∀ i j : ℕ, ∀ hi : i < es.length, ∀ hj : j < es.length, i ≤ j → es[i].time ≤ es[j].time := by
  intro i j hi hj hij
  rcases hij.lt_or_eq with h | rfl
  · exact (hes.1 j hj).2.2.2.2.1 i h hi
  · exact le_rfl

/-- Cut index: the entries with time `≤ t` form a prefix of the trace (sorted by time). -/
theorem gb_cut_index {N : ℕ} {b : PhysicalBlock N} {es : List (GroupEntry N)} (hes : EntryTraceValid b es)
    (t : ℝ) : ∃ l : ℕ, l ≤ es.length ∧ (∀ e ∈ es.take l, e.time ≤ t) ∧ (∀ e ∈ es.drop l, t < e.time) := by
  have hex : ∃ m : ℕ, m = es.length ∨ ∃ h : m < es.length, t < es[m].time :=
    ⟨es.length, Or.inl rfl⟩
  have hspec := Nat.find_spec hex
  have hmle : Nat.find hex ≤ es.length := Nat.find_min' hex (Or.inl rfl)
  refine ⟨Nat.find hex, hmle, ?_, ?_⟩
  · intro e he
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    have hjm : j < Nat.find hex := by
      rw [List.length_take] at hj; omega
    have hjl : j < es.length := lt_of_lt_of_le hjm hmle
    rw [List.getElem_take]
    by_contra hcon
    push_neg at hcon
    exact Nat.find_min hex hjm (Or.inr ⟨hjl, hcon⟩)
  · intro e he
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    rw [List.getElem_drop]
    have hmj : Nat.find hex + j < es.length := by
      rw [List.length_drop] at hj; omega
    rcases hspec with h | ⟨hmlt, htm⟩
    · omega
    · exact htm.trans_le (gb_time_mono hes _ _ hmlt hmj (by omega))

end RepulsiveChaos.BlockTestSplit
