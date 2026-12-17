module

public import CoulombCutoff.Long.S6Visits.Cylinders
public import CoulombCutoff.Long.S6Visits.Flux

/-!
# The sum of the test probabilities (rev3 §6.1)

Realises the computation of the sum of the probabilities `m_j` of the cylinder tests under the
product law at their start (rev3 L2089-2111; node B.6.4, R3.6.4): `∑_j m_j = 2 ε² (𝒜(I) + O_D(d_*))`,
with the error terms printed there: the cost of changing the ends of the cylinder, the endpoint
tests (`O(ε³)` twice) and the slow tests (`O_D(ε³η³)` per interval).

Lean form: `pairProb μ P = (μ ⊗ μ){(z, z') | P z z'}` for the product law at the start, with
`μ_t = g_t dz` the reference measure (`vlasovMeasure g t`, `g = referenceDensity ϕ Cg W fin φ N`,
rev3 `eq:g`: the paper's "product law" is that of the reference density, which is transported to
`f` with the error `C(H + ε + N^{-1}) W W` of L2102-2104). `𝒜(I)` is `collisionRate f I`
(including the factor `π/2`).
* `sum_cylinder_prob`: for `σ = ±1`, `|∑_k m_k^σ - 2 ε² 𝒜(I)| ≤ C ε² d_*` (sum over the subintervals
  of `I = [a, b]`, `|I| ≤ 2 h₀`, `H`-partition as in B.6.3);
* `endpoint_prob_le`, `slow_prob_le`: `m ≤ C ε³` and `m ≤ C ε³ η³` for the extra tests.

Reading of the constants: `C` depends on `C₁, C₂, C₃, h₀` (the constants of B.6.3, fixed before),
the data and `ϕ, C_g, κ`, and is chosen before the solution, `N`, `I` (the paper's `O_D`); the
statements hold for all `N ≥ 2` (D6).

Main declarations: `pairProb`, `sum_cylinder_prob`, `endpoint_prob_le`, `slow_prob_le`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- `m = (μ ⊗ μ){(z, z') | P z z'}`: the probability of a two-point test under the product law
`μ ⊗ μ` (rev3 L2089-2090; B.6.4). -/
noncomputable def pairProb (μ : Measure Phase) (P : Phase → Phase → Prop) : ℝ :=
  (μ.prod μ).real {p : Phase × Phase | P p.1 p.2}

/-- **Sum of the cylinder probabilities** (rev3 L2089-2111, R3.6.4; B.6.4):
`∑_j m_j = 2 ε² (𝒜(I) + O_D(d_*))` for both the upper and the lower tests. -/
theorem sum_cylinder_prob :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₁ C₂ h₀ : ℝ, 0 < C₁ → 0 < C₂ → 0 < h₀ → ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T → b - a ≤ 2 * h₀ →
    ∀ σ ∈ ({1, -1} : Set ℝ),
      |(∑ k ∈ Finset.range ⌈(b - a) / visitStep β κ N⌉₊,
          pairProb (vlasovMeasure (referenceDensity ϕ Cg W fin φ N)
              (partitionStart a (visitStep β κ N) k))
            (cylinderTest σ C₁ C₂ (visitStep β κ N) (etaScale β N) (cutoffScale β N)
              (partitionLen a b (visitStep β κ N) k))) -
        2 * cutoffScale β N ^ 2 * collisionRate f (Set.Icc a b)| ≤
      C * cutoffScale β N ^ 2 * dStar β κ N := by
  sorry

/-- **Endpoint tests** (rev3 L2105-2106, R3.6.4; B.6.4): the test `|y| ≤ ε` at a time `s ∈ [0, T]`
has probability `O(ε³)` under the product reference law. -/
theorem endpoint_prob_le :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ s ∈ Set.Icc (0 : ℝ) T,
      pairProb (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) s)
          (endpointTest (cutoffScale β N)) ≤ C * cutoffScale β N ^ 3 := by
  sorry

/-- **Slow tests** (rev3 L2105-2107, R3.6.4; B.6.4): the test `|y| ≤ C₃ ε`, `|u| < C₁ η` at a time
`s ∈ [0, T]` has probability `O(ε³ η³)` under the product reference law. -/
theorem slow_prob_le :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₁ C₃ : ℝ, 0 < C₁ → 0 < C₃ → ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ s ∈ Set.Icc (0 : ℝ) T,
      pairProb (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) s)
          (slowTest C₁ C₃ (etaScale β N) (cutoffScale β N)) ≤
        C * cutoffScale β N ^ 3 * etaScale β N ^ 3 := by
  sorry

end CoulombCutoff
