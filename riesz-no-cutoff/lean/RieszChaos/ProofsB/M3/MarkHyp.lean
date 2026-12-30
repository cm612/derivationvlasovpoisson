module

public import RieszChaos.ProofsB.M3.MomentBounds

@[expose] public section

namespace RieszChaos.ProofsB

open scoped ContDiff

/-- Regularity and pointwise velocity-jet majorants for a shell primitive. -/
def mthree_primitive_jets (p : Phase → Phase → ℝ) (E : Phase → Phase → ℝ) (A : ℝ) : Prop :=
  Measurable (Function.uncurry p) ∧
    (∃ B : ℝ, 0 ≤ B ∧ ∀ i j, |p i j| ≤ B ∧ E i j ≤ B) ∧
    ∀ x y : Pos,
      let q := fun a : Pos × Pos => p (x,a.1) (y,a.2)
      ContDiff ℝ 3 q ∧ ∀ v w : Pos, ∀ k : ℕ, k ≤ 2 →
        ‖iteratedFDeriv ℝ (k+1) q (v,w)‖ ≤ A^k * E (x,v) (y,w)

end RieszChaos.ProofsB
