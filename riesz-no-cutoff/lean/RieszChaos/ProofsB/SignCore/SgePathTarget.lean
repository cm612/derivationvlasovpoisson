module

public import RieszChaos.ProofsB.SignCore.SgmDefs

@[expose] public section

open Set
open scoped ContDiff

namespace RieszChaos.ProofsB

/-- One of the two predicted paths of block `e`, with scaled inputs and output. -/
noncomputable def sgeMarkPath {D : CutTrial} {r N₀ : ℕ}
    (n : ℕ) (p : SgmPar D r N₀) (e : Fin r) (k : Fin p.N) (x : SgmX r) : Phase :=
  scalePhase (signBPrime D.row p.N) (signH D.row p.N)
    (predictedPath D.α D.χ D.row D.flow.Φ n p.s p.N
      (sgaLeft (p.blocks e)) (sgaRight (p.blocks e)) k (p.u e) (sgmZ p x))

/-- The path input for the endpoint and the symbol. The edge budget is fixed
before the particle count. Any derivative meeting a different block gains
half the extra exponent in the contracted edge weights. -/
def SgePathTarget (D : CutTrial) : Prop :=
  ∀ r ≤ 64, ∀ J n : ℕ, ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ κ₀ : ℝ,
    0 < κ₀ ∧ ∀ κ ∈ Ioc 0 κ₀,
      ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ₀ ∈ Ioc 0 δ₁, ∃ δ₂ : ℝ, 0 < δ₂ ∧
        ∀ δ ∈ Ioc 0 δ₂, ∃ (N₀ : ℕ) (C : ℝ), 0 ≤ C ∧
          ∀ (p : SgmPar D r N₀) (e : Fin r) (k : Fin p.N),
            (k = sgaLeft (p.blocks e) ∨ k = sgaRight (p.blocks e)) →
            ContDiffOn ℝ (⊤ : ℕ∞) (sgeMarkPath n p e k) (sgmU δ δ₀ p) ∧
            ∀ x ∈ sgmU δ δ₀ p, ∀ j : ℕ, 1 ≤ j → j ≤ J →
              ∀ a : Fin j → Fin r × SgmK,
                ‖iteratedFDeriv ℝ j (sgeMarkPath n p e k) x (fun i => Pi.single (a i) 1)‖ ≤
                  C * (if ∀ i, (a i).1 = e then 1 else (p.N : ℝ) ^ (-(κ / 2))) *
                    sgmW κ m p (insert e (Finset.univ.image fun i => (a i).1)) x

end RieszChaos.ProofsB
