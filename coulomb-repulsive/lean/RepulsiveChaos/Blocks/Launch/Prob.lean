module
public import RepulsiveChaos.Blocks.Launch.Edge

/-! Product-measure tools for the launch group test (blueprint BLOCKS-PROOFS, Part LG):
one-coordinate marginals of `Measure.pi`. Upstream of `Blocks/Selection.lean`. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

/-- The marginal of one coordinate under a product of probability measures. -/
theorem pi_coord_marginal {ι α : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (i : ι) (A : Set α) :
    Measure.pi (fun _ : ι => μ) {Z : ι → α | Z i ∈ A} = μ A := by
  have hset : {Z : ι → α | Z i ∈ A} = Set.pi univ (fun j => if j = i then A else univ) := by
    ext Z
    simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h j
      split_ifs with hj
      · subst hj; exact h
      · trivial
    · intro h
      simpa using h i
  rw [hset, Measure.pi_pi]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj, measure_univ]
  · simp

end RepulsiveChaos
