module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Superadditivity of relative entropy over disjoint blocks

Realises "`ent(F_N | f^{⊗N}) ≥ ∑_blocks ent(k-marginal | f^{⊗k})`" (rev4 §2, deduction of `eq:tv`
from `eq:log`; R4.2.x, E9; node A.I6.9). For a probability law `P` on `Fin N → α` and a product
reference `ν^{⊗N}`, the entropies of the marginals on pairwise disjoint blocks of `k` labels add up
to at most the entropy of `P`; for exchangeable `P` this gives `n · ent(k-marginal) ≤ ent(P)` for
`n k ≤ N`. Differs from the paper: blocks are an arbitrary family of injective
`e : Fin n × Fin k → Fin N`; exchangeability is invariance under all permutations.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory InformationTheory
open scoped ENNReal

/-- Block superadditivity (A.I6.9): for `e : Fin n × Fin k → Fin N` injective,
`∑_b KL(P∘(Z ↦ (Z (e b i))_i) ‖ ν^{⊗k}) ≤ KL(P ‖ ν^{⊗N})`. -/
theorem klDiv_marginal_blocks_le {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {N n k : ℕ} (e : Fin n × Fin k → Fin N) (he : Function.Injective e)
    (P : Measure (Fin N → α)) [IsProbabilityMeasure P] :
    ∑ b : Fin n, klDiv (P.map (fun Z (i : Fin k) => Z (e (b, i))))
        (Measure.pi (fun _ : Fin k => ν)) ≤ klDiv P (Measure.pi (fun _ : Fin N => ν)) := by
  sorry

/-- Exchangeable case (A.I6.9): if `P` is invariant under permutations of labels and `n k ≤ N`,
then `n · KL(first-`k` marginal ‖ ν^{⊗k}) ≤ KL(P ‖ ν^{⊗N})`. -/
theorem klDiv_marginal_mul_le {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {N n k : ℕ} (hnk : n * k ≤ N) (P : Measure (Fin N → α))
    [IsProbabilityMeasure P]
    (hP : ∀ σ : Equiv.Perm (Fin N), P.map (fun Z i => Z (σ i)) = P) (hkN : k ≤ N) :
    (n : ℝ≥0∞) * klDiv (P.map (fun Z (i : Fin k) => Z (Fin.castLE hkN i)))
        (Measure.pi (fun _ : Fin k => ν)) ≤ klDiv P (Measure.pi (fun _ : Fin N => ν)) := by
  sorry

end CoulombCutoff
