module

public import RieszChaos.ProofsB.Sign.G1GraphMajorant

@[expose] public section

open Finset BigOperators

set_option linter.unusedSectionVars false

universe u

namespace RieszChaos.ProofsB.G

/-! ## The one-step chain-rule operator (concrete first induction step) -/

/-- The one-update derivative-bound operator of the chain rule (first
order, extended by subset convolution).  `B k S` is a bound for the
derivative of the path at `k` with respect to the external labels `S`;
`w k p` is the `eq:links` link weight of the update summand involving `p`. -/
noncomputable def stepBound {ι : Type u} [DecidableEq ι] [Fintype ι] (w : ι → ι → ℝ)
    (B : ι → Finset ι → ℝ) (k : ι) (S : Finset ι) : ℝ :=
  B k S + ∑ p : ι, w k p * ∑ S₁ ∈ S.powerset, B p S₁ * B k (S \ S₁)

lemma stepBound_singleton {ι : Type u} [DecidableEq ι] [Fintype ι] (w : ι → ι → ℝ)
    (B : ι → Finset ι → ℝ) (k s : ι) :
    stepBound w B k {s} =
      B k {s} + ∑ p : ι, w k p * (B p {s} * B k ∅ + B p ∅ * B k {s}) := by
  unfold stepBound
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  have hps : ({s} : Finset ι).powerset = {∅, {s}} := by
    ext t
    simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro ht
      rcases Finset.eq_empty_or_nonempty t with h | ⟨x, hx⟩
      · exact Or.inl h
      · have hts : t ≤ {s} := ht
        have hx' : x = s := by simpa using hts hx
        have : t = {s} := by
          ext y
          simp only [Finset.mem_singleton]
          constructor
          · intro hy; exact (by simpa using hts hy : y = s)
          · intro hy; rw [hy, ← hx']; exact hx
        exact Or.inr this
    · rintro (rfl | rfl)
      · exact Finset.empty_subset _
      · exact Finset.Subset.rfl
  rw [hps]
  simp [add_comm]

/-- **First induction step (G1).**  If every component `B k S` is bounded by
a graph majorant rooted at `k` covering `S`, and the values `B k S` are
nonnegative, then the one-step chain-rule bound `stepBound w B k S` is again
bounded by a graph majorant rooted at `k` covering `S`. -/
theorem step_closure {ι : Type u} [DecidableEq ι] [Fintype ι]
    {w : ι → ι → ℝ} (hw : ∀ a b, 0 ≤ w a b)
    (B : ι → Finset ι → ℝ)
    (hB : ∀ k S, GraphMajorizes ι w k S (B k S))
    (hBnn : ∀ k S, 0 ≤ B k S) :
    ∀ k S, GraphMajorizes ι w k S (stepBound w B k S) := by
  intro k S
  have hfirst : GraphMajorizes ι w k S (B k S) := hB k S
  have hinner : ∀ p : ι, GraphMajorizes ι w k S
      (w k p * ∑ S₁ ∈ S.powerset, B p S₁ * B k (S \ S₁)) := by
    intro p
    have hterm : ∀ S₁ ∈ S.powerset, GraphMajorizes ι w k S
        (w k p * B p S₁ * B k (S \ S₁)) := by
      intro S₁ hS1
      have hsub : S₁ ⊆ S := Finset.mem_powerset.mp hS1
      have hm := GraphMajorizes.merge hw (hBnn p S₁) (hBnn k (S \ S₁))
        (hB p S₁) (hB k (S \ S₁))
      have heq : S₁ ∪ (S \ S₁) = S := Finset.union_sdiff_of_subset hsub
      exact GraphMajorizes.congr heq hm
    have hsum := GraphMajorizes.sum_finset hw S.powerset hterm
    have hrewrite : (∑ S₁ ∈ S.powerset, w k p * B p S₁ * B k (S \ S₁)) =
        w k p * ∑ S₁ ∈ S.powerset, B p S₁ * B k (S \ S₁) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun S₁ _ => by ring
    exact GraphMajorizes.mono (le_of_eq hrewrite.symm) hsum
  have hsecond := GraphMajorizes.sum_finset hw (Finset.univ : Finset ι)
    (fun p _ => hinner p)
  have hsecond' : GraphMajorizes ι w k S
      (∑ p : ι, w k p * ∑ S₁ ∈ S.powerset, B p S₁ * B k (S \ S₁)) := by
    simpa using hsecond
  simpa [stepBound] using hfirst.add hsecond'

end RieszChaos.ProofsB.G
