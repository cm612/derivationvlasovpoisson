module

public import RieszChaos.ProofsB.SoftReverse.RvsDefs
public import RieszChaos.ProofsB.SoftReverse.RvsTruncScale
public import RieszChaos.ProofsB.SoftReverse.RvsGauFour
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped BigOperators

namespace RieszChaos.ProofsB

/-- Symmetry of a linear map on `V = ℝ^m`. -/
def RvsSymm {m : ℕ} (h : RvsV m →L[ℝ] RvsV m) : Prop :=
  ∀ x y : RvsV m, inner ℝ x (h y) = inner ℝ (h x) y

/-- Statement of the Lindeberg replacement `rvs_lindeberg` (G1), with the constant
`Cs s` depending on the number `s` of forms only. Bounded test functions `φ`, `C³` with
`‖∂³φ‖ ≤ M`; `P` centred, identity covariance, a.s. bounded by `K`; row bounds `R`,
off-diagonal bound `L`, Hilbert–Schmidt bound `R`. -/
def RvsLindStmt : Prop :=
  ∃ Cs : ℕ → ℝ, ∀ (m N s n : ℕ) (P : Measure (RvsV m)) [IsProbabilityMeasure P]
    (S : Fin s → Finset (Fin N)) (h : Fin s → (RvsV m →L[ℝ] RvsV m))
    (K R L M : ℝ) (φ : (Fin s → ℝ) → ℝ),
    (∫ x, x ∂P = 0) →
    (∀ a b : RvsV m, ∫ x, inner ℝ x a * inner ℝ x b ∂P = inner ℝ a b) →
    (∀ᵐ x ∂P, ‖x‖ ≤ K) →
    (∀ r, RvsSymm (h r)) →
    0 < n → (∀ r, n ≤ (S r).card) →
    (∀ r, ∀ᵐ x ∂P, ‖h r x‖ ≤ R) →
    (∀ r, ∀ᵐ x ∂P, ∀ᵐ y ∂P, |inner ℝ x (h r y)| ≤ L) →
    (∀ r, rvsHS (h r) ≤ R ^ 2) →
    ContDiff ℝ 3 φ → (∀ y, ‖iteratedFDeriv ℝ 3 φ y‖ ≤ M) →
    (∃ K', ∀ y, |φ y| ≤ K') →
    |∫ x, φ (fun r => rvsForm (h r) (S r) x) ∂(Measure.pi fun _ : Fin N => P)
        - ∫ x, φ (fun r => rvsForm (h r) (S r) x) ∂(Measure.pi fun _ : Fin N => rvsGamma m)|
      ≤ Cs s * M * N * ((n : ℝ) ^ (-2 : ℝ) * R ^ 4 + (n : ℝ) ^ (-3 : ℝ) * R ^ 2 * L ^ 2) ^ (3 / 4 : ℝ)

/-- Statement of the diagonal estimate `rvs_diag` (G1): for symmetric `h` on `ℝ^m`
and `N ≥ 1` Gaussian marks,
`∫ (rvsForm h univ x − rvsQuad h (N^{-1/2} Σ x_i))² dγ^N ≤ ‖h‖_HS² / N`. -/
def RvsDiagStmt : Prop :=
  ∀ (m N : ℕ) (h : RvsV m →L[ℝ] RvsV m), RvsSymm h → 0 < N →
    ∫ x : Fin N → RvsV m,
        (rvsForm h Finset.univ x
          - rvsQuad h ((Real.sqrt (N : ℝ))⁻¹ • ∑ i, x i)) ^ 2
          ∂(Measure.pi fun _ : Fin N => rvsGamma m)
      ≤ rvsHS h / N

/-- Gaussian-side mean estimate `rvs_gsi_mean` (G7a): `|E V̂₁ − 1| ≤ A⁻¹ exp(C B)`,
with `W, W₁` independent standard Gaussians (joint law `γ ⊗ γ`),
`V̂₁ = g_A(−rvsM h − rvsQuad h (√p W + √(1−p) W₁))`. -/
def RvsGsiMeanStmt : Prop :=
  ∃ C : ℝ, ∀ (m : ℕ) (h : RvsV m →L[ℝ] RvsV m) (p A B : ℝ),
    RvsSymm h → 0 ≤ p → p ≤ 1 → 1 ≤ A → rvsHS h ≤ B → ‖h‖ ≤ 1 / 8 →
    |∫ z, rvsTruncGA A (-rvsM h - rvsQuad h (Real.sqrt p • z.1 + Real.sqrt (1 - p) • z.2))
          ∂((rvsGamma m).prod (rvsGamma m)) - 1|
      ≤ A⁻¹ * Real.exp (C * B)

/-- Gaussian-side conditional estimate `rvs_gsi_cond` (G7a), with `W, W₁, W₂` independent
standard Gaussians, `U_j = √p W + √(1−p) W_j`, `V̂_j = g_A(−rvsM h − rvsQuad h U_j)`,
`V̂ = g_A(−rvsM hp − rvsQuad hp W)`, with `‖h‖_HS² ≤ B`, `‖hp‖_HS² ≤ B`, under the hypothesis `hp (x + (1−p) h x) = p h x`. -/
def RvsGsiCondStmt : Prop :=
  ∃ C : ℝ, ∀ (m : ℕ) (h hp : RvsV m →L[ℝ] RvsV m) (p A B : ℝ),
    RvsSymm h → RvsSymm hp → 0 ≤ p → p ≤ 1 → 1 ≤ A →
    rvsHS h ≤ B → rvsHS hp ≤ B → ‖h‖ ≤ 1 / 8 →
    (∀ x, hp (x + (1 - p) • h x) = p • h x) →
    0 ≤ ∫ z : RvsV m × (RvsV m × RvsV m),
          (rvsTruncGA A (-rvsM h - rvsQuad h (Real.sqrt p • z.1 + Real.sqrt (1 - p) • z.2.1))
            * rvsTruncGA A (-rvsM h - rvsQuad h (Real.sqrt p • z.1 + Real.sqrt (1 - p) • z.2.2))
           - 2 * rvsTruncGA A (-rvsM h - rvsQuad h (Real.sqrt p • z.1 + Real.sqrt (1 - p) • z.2.1))
              * rvsTruncGA A (-rvsM hp - rvsQuad hp z.1)
           + rvsTruncGA A (-rvsM hp - rvsQuad hp z.1) ^ 2)
          ∂((rvsGamma m).prod ((rvsGamma m).prod (rvsGamma m)))
      ∧ ∫ z : RvsV m × (RvsV m × RvsV m),
          (rvsTruncGA A (-rvsM h - rvsQuad h (Real.sqrt p • z.1 + Real.sqrt (1 - p) • z.2.1))
            * rvsTruncGA A (-rvsM h - rvsQuad h (Real.sqrt p • z.1 + Real.sqrt (1 - p) • z.2.2))
           - 2 * rvsTruncGA A (-rvsM h - rvsQuad h (Real.sqrt p • z.1 + Real.sqrt (1 - p) • z.2.1))
              * rvsTruncGA A (-rvsM hp - rvsQuad hp z.1)
           + rvsTruncGA A (-rvsM hp - rvsQuad hp z.1) ^ 2)
          ∂((rvsGamma m).prod ((rvsGamma m).prod (rvsGamma m)))
      ≤ C * A⁻¹ ^ 2 * Real.exp (C * B)

end RieszChaos.ProofsB
