module

public import CoulombCutoff.MainTheoremLong

/-!
# Many tests at deterministic times (rev3 `eq:manytests`)

Realises `eq:manytests` of rev3 (L248-261; node B.1.9, R3.1.3): if `𝒜_j` are tests at deterministic
times `t_j ∈ [0,T]`, then
`ℙ(∃ j : Z(t_j) ∈ 𝒜_j) ≤ C N^{-D} + exp(C N^{α_β + ν}) ∑_j f_{t_j}^{⊗N}(𝒜_j)`.
"Indeed the exceptional probability is paid only once, and on the complement the density ratio is
bounded at each time."

Lean form: finitely many tests `𝒜_j ⊆ Config N`, `j < m`, arbitrary sets (outer measures on both
sides, D3), with `ℙ` the `initialLaw`-measure of `{Z₀ | ∃ j, Φ(t_j) Z₀ ∈ 𝒜_j}` and
`f_t^{⊗N}` is `productLaw f t N`. Hypotheses of Theorem 1 as in `LongMainStatement`; `C` depends on
`ω, T, β, c, C₀, D, ν` and the datum and is chosen before `f`, `N`, `K_ε`, `Φ`, `m`, `t_j`, `𝒜_j`.

Main declarations: `manytests_bound`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **`eq:manytests`** (rev3 L248-253, R3.1.3; B.1.9). -/
theorem manytests_bound :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25), ∀ c : ℝ, 0 < c →
    ∀ C₀ D ν : ℝ, 0 < D → 0 < ν →
    ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin → ∃ C : ℝ,
      ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      (β ≤ 67 / 120 ∨ DispersionHyp ω f T c) →
      ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
      ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
      ∀ m : ℕ, ∀ t : Fin m → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) T) → ∀ A : Fin m → Set (Config N),
        initialLaw fin N {Z₀ | ∃ j, Φ (t j) Z₀ ∈ A j} ≤
          ENNReal.ofReal (C * (N : ℝ) ^ (-D)) +
            ENNReal.ofReal (Real.exp (C * (N : ℝ) ^ (alphaBeta β + ν))) *
              ∑ j, productLaw f (t j) N (A j) := by
  sorry

end CoulombCutoff
