module

public import RieszChaos.Soft.Trajectory
public import RieszChaos.Setting.Linearised
public import RieszChaos.Setting.Empirical
public import RieszChaos.Setting.Measures

/-!
# Forward-dynamics input for the logarithmic limit (`sof_process_limit`)

`SofForwardInput h T S` packages the analytic consequences of the forward
dynamics that the proof of the first half of `theorem_soft` consumes.  The
kernels `A N t` are the two-point kernels whose pair statistics give the
fluctuations of the log-likelihood `Λ_{N,t}`, and `a N t` is the mean term.

The clauses are stated for `N ≥ N₀` and `s, t, u ∈ [0,T]`, with the
one-particle law `μ = vlasovMeasure f 0` (so `initialProductLaw (f 0) N`
is its `N`-fold product).
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace RieszChaos.ProofsB

/-- The analytic forward-dynamics input of the logarithmic limit. -/
structure SofForwardInput {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds}
    {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ}
    (h : SoftSetup σ T0 χ B f fd) (T : ℝ)
    (S : (N : ℕ) → ℝ → Config N → Config N) : Prop where
  /-- a constant `C ≥ 1` in all bounds -/
  bounds : ∃ C : ℝ, 1 ≤ C ∧ ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∃ A : ℕ → ℝ → Phase → Phase → ℝ,
    ∃ a : ℕ → ℝ → ℝ,
    -- measurability, symmetry, separate centring
    (∀ N, N₀ ≤ N → ∀ t ∈ Icc (0:ℝ) T, Measurable (Function.uncurry (A N t))) ∧
    (∀ N, N₀ ≤ N → ∀ t ∈ Icc (0:ℝ) T, ∀ z w, A N t z w = A N t w z) ∧
    (∀ N, N₀ ≤ N → ∀ t ∈ Icc (0:ℝ) T,
      IsSeparatelyCentredKernel (vlasovMeasure f 0) (A N t)) ∧
    (∀ N, N₀ ≤ N → ∀ z w, A N 0 z w = 0) ∧
    (∀ N, N₀ ≤ N → a N 0 = 0) ∧
    -- uniform bound on the kernels
    (∀ N, N₀ ≤ N → ∀ t ∈ Icc (0:ℝ) T, ∀ z w,
      |A N t z w| ≤ C * (N : ℝ) ^ σ) ∧
    -- row bound (sharpened: linear in `t ℓ_N`)
    (∀ N, N₀ ≤ N → ∀ t ∈ Icc (0:ℝ) T, ∀ z,
      ∫ w, (A N t z w) ^ 2 ∂(vlasovMeasure f 0) ≤
        C * (1 + t * softLogScale σ N)) ∧
    -- covariance: `∫∫ A_t A_u = 4 ℓ β(t ∧ u) + o(1 + (t ∧ u) ℓ)`, uniformly in `t, u`
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ t ∈ Icc (0:ℝ) T, ∀ u ∈ Icc (0:ℝ) T,
      |∫ z, ∫ w, A N t z w * A N u z w ∂(vlasovMeasure f 0)
          ∂(vlasovMeasure f 0)
        - 4 * softLogScale σ N * softBeta f (min t u)|
        ≤ ε * (1 + min t u * softLogScale σ N)) ∧
    -- Hilbert–Schmidt-type quartic bound: `(t ∧ u)² (t ∨ u) ℓ`
    (∀ N, N₀ ≤ N → ∀ t ∈ Icc (0:ℝ) T, ∀ u ∈ Icc (0:ℝ) T,
      ∫ z, ∫ w, (∫ y, A N t z y * A N u y w ∂(vlasovMeasure f 0)) ^ 2
          ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0)
        ≤ C * (min t u) ^ 2 * (max t u * softLogScale σ N)) ∧
    -- mean term: `a_t = ℓ β(t) + o(1 + t √ℓ)`, uniformly in `t`
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ t ∈ Icc (0:ℝ) T,
      |a N t - softLogScale σ N * softBeta f t| ≤ ε * (1 + t * Real.sqrt (softLogScale σ N))) ∧
    -- continuity in the time variable
    (∀ N, N₀ ≤ N → ∀ z w, ContinuousOn (fun t => A N t z w) (Icc (0:ℝ) T)) ∧
    (∀ N, N₀ ≤ N → ContinuousOn (fun t => a N t) (Icc (0:ℝ) T)) ∧
    -- fourth-moment modulus of the pair statistics
    (∀ N, N₀ ≤ N → ∀ s ∈ Icc (0:ℝ) T, ∀ t ∈ Icc (0:ℝ) T,
      ∫ Z : Config N,
          (pairKernelAverage (A N t) Z - pairKernelAverage (A N s) Z) ^ 4
            ∂(initialProductLaw (f 0) N)
        ≤ C * (softLogScale σ N * |t - s|) ^ 2) ∧
    -- remainder of the likelihood
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun N : ℕ => initialProductLaw (f 0) N
          {Z : Config N | ∃ t ∈ Icc (0:ℝ) T,
            ε < |pathLogRatio (S N) (fd N) (f 0) t Z - pairKernelAverage (A N t) Z
              - a N t|})
        atTop (𝓝 0))

end RieszChaos.ProofsB
