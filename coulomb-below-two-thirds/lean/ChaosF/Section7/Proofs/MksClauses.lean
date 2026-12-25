module

public import ChaosF.Section7.RestartDefs

/-! # The three clauses `count`, `slow`, `edge` of `MarkSums` (Job MKa, TeX L8060-8262)

Each clause is a `Prop` `mks_*P` with the body of the corresponding field of `MarkSums` (RestartDefs.lean l.183), verbatim, with
`y = ypos F L back Z` supplied by the caller.  The theorems `mks_count_marks`, `mks_slow`, `mks_edge` state them in the form `OnArray`,
as `mark_sums_test` does (ArrayNodes.lean l.115).  The proofs are in `MksCount.lean`, `MksSlow.lean` and `MksEdge.lean`.
Exponent check (script in the scratchpad, mks/budget.py; target `N tau rho f'` = N^{2-1874071 eta} outer, N^{2-1930663 eta} inner;
budget `p h` = N^{-119268 eta} outer, N^{-160565 eta} inner): the naive tuple route with coarse masses M = N^3 (ℓR²)(h'R²) and degree 1
gives exactly the target at the outer level (no slack) and is below it at the inner level; the degree factor D is not yet bounded.
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set Classical

/-- The field `count` of `MarkSums`. -/
def mks_CountP {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N)
    (y : Fin N → Fin N → ℝ → Pos) (κ Λ₁ : ℝ) (S : Finset (Fin N)) : Prop :=
  ∀ z ∈ Icc (F.E.ε N) (scRho N), ∑ i ∈ S, ∑ j ∈ S.erase i, Uw F L back Z y κ z (Icc L.I.b L.T') i j *
    (((S.erase i).erase j).filter (Marked' F L back Z i)).card ≤ Λ₁ * (N * scTau N * scRho N * L.f')

/-- The field `slow` of `MarkSums`. -/
def mks_SlowP {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N)
    (y : Fin N → Fin N → ℝ → Pos) (κ Λ₁ : ℝ) (S₀ S : Finset (Fin N)) : Prop :=
  L.Outer → ∀ z ∈ Icc (F.E.ε N) (scRho N), ∑ i ∈ S, ∑ j ∈ S.erase i, Uw F L back Z y κ z (Icc L.I.b L.T') i j *
    (((S.erase i).erase j).filter fun k => Marked' F L back Z i k ∧ (SlowAt F L back Z S₀ i ∨ SlowAt F L back Z S₀ k)).card ≤
      Λ₁ * (N * scTau N * scRho N * L.f' * (scum N ^ 3 + N * L.I.h * L.I.d ^ 2 * scum N ^ 4))

/-- The field `edge` of `MarkSums`. -/
def mks_EdgeP {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N)
    (y : Fin N → Fin N → ℝ → Pos) (κ Λ₁ : ℝ) (S : Finset (Fin N)) : Prop :=
  ∀ z ∈ Icc (F.E.ε N) (scRho N), ∑ i ∈ S, ∑ j ∈ S.erase i, Uw F L back Z y κ z (Icc L.I.b L.T') i j *
    ∑ k ∈ ((S.erase i).erase j).filter (Marked' F L back Z i),
      charge N / (scRf N * max (scRf N / L.h') ‖(Z i).2 - (Z k).2‖ ^ 2) ≤
        Λ₁ * (N * scTau N * scRho N * L.f' * (charge N / scRf N))

end ChaosF.Proofs
