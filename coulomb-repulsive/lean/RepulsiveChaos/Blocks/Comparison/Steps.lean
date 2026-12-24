module
public import RepulsiveChaos.Blocks.Comparison.Defs
public import RepulsiveChaos.Blocks.Comparison.Chain
public import RepulsiveChaos.Blocks.Comparison.Partition

/-! (LW2-4) Step facts for `block_work_comparison` (plan `BlockTestSplit.lean`, Part LW): the wrapper of the
generic grid lemma `lw_grid_steps` (`Chain.lean`) with the data of `LWCtx`. Does not import `Blocks/Endgame.lean`. -/

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open MeasureTheory Set Classical

variable {N : ℕ}

/-- (LW2-4) Step facts: `ab.1 ≤ ab.2`, `ab.2 - ab.1 ≤ stepLength tuning N`, `0 ≤ ab.1 - t₀`, `ab.2 - t₀ ≤ len` for `ab ∈ β`
(`shortIntervals` is `(min t (j L), min t ((j+1) L))`, `t = t₀+len`, `β` chain from `t₀`);
`∑_{ab∈β} (ab.2 - ab.1) = len` (telescoping along the chain); `β.length ≤ len/stepLength + 1` (all steps but the last have length exactly `stepLength`: consecutive entries of `shortIntervals` with `min t ((j+1)L) = (j+1)L`); and `stepLength = c₁ c₀ D`.  [~60 lines]
Edge: `len = 0` (`β` is one degenerate step `(t₀,t₀)` or empty intervals: both sums are `0`). -/
theorem steps_facts (δ σ T pad Cdata cdata Csize Cfar C₀ Cstar : ℝ) (m₀ : ℕ) (tuning : StepTuning) (f : ℝ → Phase → ℝ)
    (β : List (ℝ × ℝ)) (b : PhysicalBlock N) (es : List (GroupEntry N)) (h : LWCtx δ σ T pad Cdata cdata Csize Cfar C₀ Cstar m₀ tuning f β b es) :
    (∀ ab ∈ β, ab.1 ≤ ab.2 ∧ ab.2 - ab.1 ≤ stepLength tuning N ∧ 0 ≤ ab.1 - b.t₀ ∧ ab.2 - b.t₀ ≤ b.len) ∧
    (β.map (fun ab => ab.2 - ab.1)).sum = b.len ∧ (β.length:ℝ) ≤ b.len/stepLength tuning N + 1 :=
by
  have hmem : ∀ ab ∈ β, ab ∈ (List.range ⌈(b.t₀+b.len)/stepLength tuning N⌉₊).map
      (fun j : ℕ => (min (b.t₀+b.len) ((j:ℝ)*stepLength tuning N), min (b.t₀+b.len) (((j:ℝ)+1)*stepLength tuning N))) := by
    intro ab hab
    have hm := h.steps.2.2.2.2 ab hab
    rw [shortIntervals_eq] at hm
    exact hm
  exact lw_grid_steps β (stepLength tuning N) b.t₀ b.len h.time.1.1 h.time.2.2.1
    h.steps.1 h.steps.2.1 h.steps.2.2.1 h.steps.2.2.2.1 hmem

end RepulsiveChaos.BlockTestSplit
