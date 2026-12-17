module

public import CoulombCutoff.Long.S6Visits.SumProb

/-!
# Concentration of the pair counts (rev3 §6.1)

Realises the last two paragraphs of the proof of Theorem 3 before the grid (rev3 L2113-2126; node
B.6.5, R3.6.5): the number of pairs `i < j` satisfying a cylinder test concentrates around
`binom(N,2) m_j` with error `C_A (N √(p m_j) + p²)` outside probability `e^{-A p}` (by `eq:glz` for the
centred kernel, Schur's test and Bernstein), and, after the transfer `eq:transfer` and summation
over the subintervals by Cauchy-Schwarz, the error after division by `N² ε²` is
`≲_D √(p/H)/(Nε) + p²/(H N² ε²) = d_* + p d_*² ≲ d_*`.

Lean form:
* `pair_count_exponents`: the exact identities `√(p/H)/(Nε) = d_*` and `p²/(H N² ε²) = p d_*²`;
* `pair_count_concentration`: for every `A ≥ 1`, test start `t ∈ [0, T]` and length `l ∈ [0, H]`, and
  `σ = ±1`, under `μ_t^{⊗N}` (`μ_t = g_t dz`, the reference measure; the independent configuration at
  the start, B.2.8) the exceptional set has outer measure `≤ e^{-A p}`;
* `pair_count_sum`: along the true flow, outside an `initialLaw`-set of outer measure `≤ C N^{-D}`,
  `|∑_k (#tests_k - binom(N,2) m_k)| ≤ C N² ε² d_*` (the sum over the partition of `I`),
  for the upper and lower tests.

* `extra_count_concentration` (G40, "for each indicator", L2113-2121): the same bound for the
  endpoint tests `|y| ≤ ε` and the slow tests `|y| ≤ C₃ ε`, `|u| < C₁ η` of the upper bound in
  `cylinder_tests` (their row probabilities are `O(ε³) ≤ O(ε²)`, so the `eq:glz`/Schur/Bernstein
  argument is the same);
* `extra_count_sum` (G40): along the true flow, outside an `initialLaw`-set of outer measure
  `≤ C N^{-D}`, the endpoint counts at `a` and at `b` and the sum over the partition of the slow
  counts are within `C N² ε² d_*` of `binom(N,2) m`.

Reading of the constants: `C_A` depends on `A` and `C₁, C₂` only through the data; in
`pair_count_sum`, `C` depends on `D`, `C₁, C₂, h₀` and the data, and is chosen before the
solution (the paper's `≲_D`). All for `N ≥ 2` (D6) and with outer measure (D3); `binom(N,2)` is
`N (N - 1)/2` in `ℝ`.

Main declarations: `pair_count_exponents`, `pair_count_concentration`, `pair_count_sum`,
`extra_count_concentration`, `extra_count_sum`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The identities `√(p/H)/(N ε) = d_*` and `p²/(H N² ε²) = p d_*²` (rev3 L2124-2126, R3.6.5; B.6.5),
from `d_*³ = p η/(N² ε³)` and `H = d_* ε/η`, for `N ≥ 1` (all scales are positive powers of `N`). -/
theorem pair_count_exponents (β κ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    Real.sqrt (pLong β κ N / visitStep β κ N) / (N * cutoffScale β N) = dStar β κ N ∧
    pLong β κ N ^ 2 / (visitStep β κ N * (N : ℝ) ^ 2 * cutoffScale β N ^ 2) =
      pLong β κ N * dStar β κ N ^ 2 := by
  sorry

/-- **Concentration of one test** (rev3 L2113-2121, R3.6.5; B.6.5): for a cylinder test at a
deterministic time `t ∈ [0, T]` (length `l ∈ [0, H]`) and `A ≥ 1`, outside a set of `μ_t^{⊗N}`-outer
measure `≤ e^{-A p}`, the pair count differs from `binom(N,2) m` by at most
`C_A (N √(p m) + p²)`, `m = pairProb μ_t test`. -/
theorem pair_count_concentration :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₁ C₂ : ℝ, 0 < C₁ → 0 < C₂ → ∀ A : ℝ, 1 ≤ A → ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ l ∈ Set.Icc (0 : ℝ) (visitStep β κ N),
    ∀ σ ∈ ({1, -1} : Set ℝ),
      Measure.pi (fun _ : Fin N => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
          {Z | C * (N * Real.sqrt (pLong β κ N *
                pairProb (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
                  (cylinderTest σ C₁ C₂ (visitStep β κ N) (etaScale β N) (cutoffScale β N) l)) +
              pLong β κ N ^ 2) <
            |(pairTestCount (cylinderTest σ C₁ C₂ (visitStep β κ N) (etaScale β N)
                (cutoffScale β N) l) Z : ℝ) -
              (N : ℝ) * (N - 1) / 2 *
                pairProb (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
                  (cylinderTest σ C₁ C₂ (visitStep β κ N) (etaScale β N) (cutoffScale β N) l)|} ≤
        ENNReal.ofReal (Real.exp (-(A * pLong β κ N))) := by
  sorry

/-- **Summed concentration along the flow** (rev3 L2113-2126, R3.6.5; B.6.5): after `eq:transfer`
and summation over the subintervals of `I = [a, b]` (`|I| ≤ 2 h₀`), with probability `≥ 1 - C N^{-D}`,
`|∑_k (#tests_k - binom(N,2) m_k)| ≤ C N² ε² d_*`. -/
theorem pair_count_sum :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₀ C₁ C₂ h₀ D : ℝ, 0 < C₁ → 0 < C₂ → 0 < h₀ → 0 < D →
    ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T → b - a ≤ 2 * h₀ → ∀ σ ∈ ({1, -1} : Set ℝ),
      initialLaw fin N {Z₀ |
        C * (N : ℝ) ^ 2 * cutoffScale β N ^ 2 * dStar β κ N <
          |∑ k ∈ Finset.range ⌈(b - a) / visitStep β κ N⌉₊,
            ((pairTestCount (cylinderTest σ C₁ C₂ (visitStep β κ N) (etaScale β N)
                (cutoffScale β N) (partitionLen a b (visitStep β κ N) k))
                (Φ (partitionStart a (visitStep β κ N) k) Z₀) : ℝ) -
              (N : ℝ) * (N - 1) / 2 *
                pairProb (vlasovMeasure (referenceDensity ϕ Cg W fin φ N)
                    (partitionStart a (visitStep β κ N) k))
                  (cylinderTest σ C₁ C₂ (visitStep β κ N) (etaScale β N) (cutoffScale β N)
                    (partitionLen a b (visitStep β κ N) k)))|} ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (-D)) := by
  sorry

/-- **Concentration of the endpoint and slow tests** (rev3 L2113-2121, "for each indicator";
R3.6.5; B.6.5, G40): at a deterministic time `s ∈ [0, T]` and for `A ≥ 1`, for `P` the endpoint test
`|y| ≤ ε` or the slow test `|y| ≤ C₃ ε`, `|u| < C₁ η`, outside a set of `μ_s^{⊗N}`-outer measure
`≤ e^{-A p}` the pair count differs from `binom(N,2) m` by at most `C_A (N √(p m) + p²)`,
`m = pairProb μ_s P`. -/
theorem extra_count_concentration :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₁ C₃ : ℝ, 0 < C₁ → 0 < C₃ → ∀ A : ℝ, 1 ≤ A → ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ s ∈ Set.Icc (0 : ℝ) T,
    ∀ P ∈ ({endpointTest (cutoffScale β N),
        slowTest C₁ C₃ (etaScale β N) (cutoffScale β N)} : Set (Phase → Phase → Prop)),
      Measure.pi (fun _ : Fin N => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) s)
          {Z | C * (N * Real.sqrt (pLong β κ N *
                pairProb (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) s) P) +
              pLong β κ N ^ 2) <
            |(pairTestCount P Z : ℝ) -
              (N : ℝ) * (N - 1) / 2 *
                pairProb (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) s) P|} ≤
        ENNReal.ofReal (Real.exp (-(A * pLong β κ N))) := by
  sorry

/-- **Summed concentration of the endpoint and slow tests along the flow** (rev3 L2105-2126,
R3.6.4-R3.6.5; B.6.5, G40): for `I = [a, b]`, `|I| ≤ 2 h₀`, with probability `≥ 1 - C N^{-D}` the
endpoint counts at `a` and at `b` and the sum over the `H`-partition of the slow counts are within
`C N² ε² d_*` of `binom(N,2) m` (after `eq:transfer`, as in `pair_count_sum`). -/
theorem extra_count_sum :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₀ C₁ C₃ h₀ D : ℝ, 0 < C₁ → 0 < C₃ → 0 < h₀ → 0 < D →
    ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T → b - a ≤ 2 * h₀ →
      initialLaw fin N {Z₀ |
        C * (N : ℝ) ^ 2 * cutoffScale β N ^ 2 * dStar β κ N <
            |(pairTestCount (endpointTest (cutoffScale β N)) (Φ a Z₀) : ℝ) -
              (N : ℝ) * (N - 1) / 2 *
                pairProb (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) a)
                  (endpointTest (cutoffScale β N))| ∨
        C * (N : ℝ) ^ 2 * cutoffScale β N ^ 2 * dStar β κ N <
            |(pairTestCount (endpointTest (cutoffScale β N)) (Φ b Z₀) : ℝ) -
              (N : ℝ) * (N - 1) / 2 *
                pairProb (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) b)
                  (endpointTest (cutoffScale β N))| ∨
        C * (N : ℝ) ^ 2 * cutoffScale β N ^ 2 * dStar β κ N <
          |∑ k ∈ Finset.range ⌈(b - a) / visitStep β κ N⌉₊,
            ((pairTestCount (slowTest C₁ C₃ (etaScale β N) (cutoffScale β N))
                (Φ (partitionStart a (visitStep β κ N) k) Z₀) : ℝ) -
              (N : ℝ) * (N - 1) / 2 *
                pairProb (vlasovMeasure (referenceDensity ϕ Cg W fin φ N)
                    (partitionStart a (visitStep β κ N) k))
                  (slowTest C₁ C₃ (etaScale β N) (cutoffScale β N)))|} ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (-D)) := by
  sorry

end CoulombCutoff
